#!/usr/bin/env python3
"""
scripts/verify_ledger.py

Automated Invariant Validator for Ledger/facts/*.md (local + CI 1-to-1 parity).

Validates:
1. Outward Frontmatter: Strict compliance with GeometricFactCard (extra="forbid").
   Uses `phosphene.core` / `phosphene.frontmatters` / `phosphene.mdrag` when installed,
   and falls back cleanly to strict Pydantic + PyYAML validation in minimal CI runners.
2. Inward CommonMark Structure: Presence of Hot Lookup Table and numbered narrative sections.
3. Lifecycle Invariants & Real Lean Symbol Resolution:
   - 'formalized_test' requires bindings.unit_test to resolve to a real declaration in Lean.
   - 'proved' requires both bindings.unit_test and bindings.theorem to resolve in Lean.
   - Valid category: characteristic | hierarchy_descent | ideal_element | coordinatization.
   - Valid status: collected | minimized | formalized_test | proved.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path
from typing import Dict, List, Optional, Tuple

from pydantic import BaseModel, ConfigDict, Field, field_validator

try:
    from phosphene.core.models import InvariantStatic as _BaseModel
    from phosphene.frontmatters.core.manager import FrontmatterManager
    from phosphene.mdrag.engine import MarkdownEngine

    HAS_PHOSPHENE = True
except ImportError:
    import yaml

    class _BaseModel(BaseModel):  # type: ignore[no-redef]
        model_config = ConfigDict(extra="forbid", frozen=True)

    HAS_PHOSPHENE = False


VALID_CATEGORIES = {
    "characteristic",
    "hierarchy_descent",
    "ideal_element",
    "coordinatization",
}

VALID_STATUSES = {
    "collected",
    "minimized",
    "formalized_test",
    "proved",
}


class FactBindings(_BaseModel):
    unit_test: Optional[str] = None
    theorem: Optional[str] = None


class GeometricFactCard(_BaseModel):
    uri: str
    id: str
    category: str
    title: str
    target_model: str
    status: str
    bindings: FactBindings = Field(default_factory=FactBindings)
    references: Dict[str, str] = Field(default_factory=dict)
    tags: List[str] = Field(default_factory=list)

    @field_validator("category")
    @classmethod
    def validate_category(cls, v: str) -> str:
        if v not in VALID_CATEGORIES:
            raise ValueError(
                f"Invalid category '{v}'. Must be one of: {sorted(VALID_CATEGORIES)}"
            )
        return v

    @field_validator("status")
    @classmethod
    def validate_status(cls, v: str) -> str:
        if v not in VALID_STATUSES:
            raise ValueError(
                f"Invalid status '{v}'. Must be one of: {sorted(VALID_STATUSES)}"
            )
        return v


def parse_frontmatter(text: str) -> Tuple[GeometricFactCard, str]:
    if HAS_PHOSPHENE:
        manager = FrontmatterManager(GeometricFactCard)
        card, body, _raw_yaml = manager.load(text)
        return card, body

    m = re.match(r"^---\s*\n(.*?)\n---\s*\n(.*)$", text, re.DOTALL)
    if not m:
        raise ValueError("Missing or malformed YAML frontmatter block")
    raw = yaml.safe_load(m.group(1))
    if not isinstance(raw, dict):
        raise ValueError("YAML frontmatter must deserialize to a mapping")
    card = GeometricFactCard.model_validate(raw)
    return card, m.group(2)


def lean_symbol_exists(repo_root: Path, fqn: str, expected_root: str) -> Tuple[bool, str]:
    """Verify that a fully-qualified Lean declaration name resolves to a real declaration."""
    parts = [p.strip() for p in fqn.split(".") if p.strip()]
    if len(parts) < 2:
        return False, f"binding '{fqn}' must be a fully-qualified Lean name (e.g. {expected_root}.Mod.ident)"
    if parts[0] != expected_root:
        return False, f"binding '{fqn}' must reside under `{expected_root}.*`"

    decl_name = parts[-1]
    ns_prefix = ".".join(parts[:-1])
    decl_pat = re.compile(
        rf"^\s*(?:private\s+|protected\s+)?(?:def|theorem|lemma|abbrev|instance)\s+{re.escape(decl_name)}\b",
        re.MULTILINE,
    )

    # 1. Direct module path lookup (e.g. UnitTests.GeometryCases.foo -> UnitTests/GeometryCases.lean)
    direct_path = repo_root.joinpath(*parts[:-1]).with_suffix(".lean")
    if direct_path.exists():
        src = direct_path.read_text(encoding="utf-8")
        if decl_pat.search(src):
            return True, str(direct_path.relative_to(repo_root))

    # 2. Fallback: scan <expected_root>/**/*.lean for matching namespace + declaration
    root_dir = repo_root / expected_root
    if root_dir.exists():
        ns_pat = re.compile(rf"^\s*namespace\s+{re.escape(ns_prefix)}\b", re.MULTILINE)
        for lean_file in sorted(root_dir.rglob("*.lean")):
            src = lean_file.read_text(encoding="utf-8")
            if ns_pat.search(src) and decl_pat.search(src):
                return True, str(lean_file.relative_to(repo_root))

    return False, f"could not resolve Lean declaration `{fqn}` under `{expected_root}/`"


def verify_card(card_path: Path, repo_root: Path) -> List[str]:
    errors: List[str] = []
    rel_path = card_path.relative_to(repo_root)

    try:
        text = card_path.read_text(encoding="utf-8")
    except Exception as e:
        return [f"{rel_path}: Failed to read file: {e}"]

    try:
        card, body = parse_frontmatter(text)
    except Exception as e:
        return [f"{rel_path}: Frontmatter/Schema validation failed: {e}"]

    # Lifecycle & Lean symbol resolution checks
    if card.status in ("formalized_test", "proved"):
        if not card.bindings.unit_test:
            errors.append(
                f"{rel_path}: status '{card.status}' requires non-empty bindings.unit_test"
            )
        else:
            ok, detail = lean_symbol_exists(repo_root, card.bindings.unit_test, "UnitTests")
            if not ok:
                errors.append(f"{rel_path}: {detail}")

    if card.status == "proved":
        if not card.bindings.theorem:
            errors.append(
                f"{rel_path}: status 'proved' requires non-empty bindings.theorem"
            )
        else:
            ok, detail = lean_symbol_exists(repo_root, card.bindings.theorem, "Proofs")
            if not ok:
                errors.append(f"{rel_path}: {detail}")

    # Optional Phosphene MarkdownEngine AST validation when installed
    if HAS_PHOSPHENE:
        try:
            engine = MarkdownEngine()
            ast = engine.read(text=text, filepath=card.uri)
            if not ast.blocks:
                errors.append(f"{rel_path}: MarkdownEngine parsed zero blocks from document")
        except Exception as e:
            errors.append(f"{rel_path}: MarkdownEngine failed to parse document: {e}")

    # CommonMark body structural invariants
    if "## Hot Lookup Table" not in body:
        errors.append(f"{rel_path}: Missing '## Hot Lookup Table' section")
    if "## 1. Synthetic Context" not in body and "## 1." not in body:
        errors.append(f"{rel_path}: Missing '## 1. Synthetic Context & Historical Expectation' section")
    if "## 2. Realization Fact" not in body and "## 2." not in body:
        errors.append(f"{rel_path}: Missing '## 2. Realization Fact & Algebraic Derivation' section")

    return errors


def main() -> int:
    repo_root = Path(__file__).resolve().parent.parent
    facts_dir = repo_root / "Ledger" / "facts"

    if not facts_dir.exists():
        print(f"Directory {facts_dir} does not exist.")
        return 1

    card_paths = sorted(facts_dir.glob("*.md"))
    if not card_paths:
        print(f"No fact cards found in {facts_dir.relative_to(repo_root)}.")
        return 1

    mode = "phosphene-stack" if HAS_PHOSPHENE else "pydantic+pyyaml"
    print(
        f"Scanning {len(card_paths)} fact card(s) in {facts_dir.relative_to(repo_root)} [{mode}]..."
    )

    total_errors: List[str] = []
    for path in card_paths:
        errs = verify_card(path, repo_root)
        if errs:
            total_errors.extend(errs)
        else:
            print(f"  ✔ {path.relative_to(repo_root)}")

    if total_errors:
        print("\nLedger Verification FAILED with errors:")
        for err in total_errors:
            print(f"  ✖ {err}")
        return 1

    print("\nLedger Verification PASSED: All fact cards satisfy schema, AST, and Lean binding invariants.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
