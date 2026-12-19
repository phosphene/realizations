#!/usr/bin/env python3
"""
scripts/verify_ledger.py

Automated Invariant Validator for Ledger/facts/*.md.

Validates:
1. Outward Frontmatter: Strict compliance with GeometricFactCard (InvariantStatic, extra="forbid").
2. Inward CommonMark AST: Structural integrity verified via MarkdownEngine (presence of Hot Lookup Table and semantic blocks).
3. Lifecycle Invariants:
   - 'formalized_test' requires bindings.unit_test to be defined.
   - 'proved' requires bindings.unit_test and bindings.theorem to be defined.
   - Valid category: characteristic | hierarchy_descent | ideal_element | coordinatization.
   - Valid status: collected | minimized | formalized_test | proved.
"""

from __future__ import annotations

import sys
from pathlib import Path
from typing import Dict, List, Optional

from pydantic import Field, field_validator

from phosphene.core.models import InvariantStatic
from phosphene.frontmatters.core.manager import FrontmatterManager
from phosphene.mdrag.engine import MarkdownEngine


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


class FactBindings(InvariantStatic):
    unit_test: Optional[str] = None
    theorem: Optional[str] = None


class GeometricFactCard(InvariantStatic):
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


def verify_card(card_path: Path, repo_root: Path) -> List[str]:
    errors: List[str] = []
    rel_path = card_path.relative_to(repo_root)

    # 1. Read file and extract frontmatter + markdown body
    try:
        text = card_path.read_text(encoding="utf-8")
    except Exception as e:
        return [f"{rel_path}: Failed to read file: {e}"]

    manager = FrontmatterManager()
    try:
        res = manager.extract(text)
        metadata_dict = res.metadata
        body = res.content
    except Exception as e:
        return [f"{rel_path}: Frontmatter extraction failed: {e}"]

    # 2. Validate Frontmatter Schema
    try:
        card = GeometricFactCard.model_validate(metadata_dict)
    except Exception as e:
        errors.append(f"{rel_path}: Schema validation failed: {e}")
        return errors

    # 3. Check Lifecycle Bindings
    if card.status == "formalized_test":
        if not card.bindings.unit_test:
            errors.append(
                f"{rel_path}: status 'formalized_test' requires non-empty bindings.unit_test"
            )
    elif card.status == "proved":
        if not card.bindings.unit_test:
            errors.append(
                f"{rel_path}: status 'proved' requires non-empty bindings.unit_test"
            )
        if not card.bindings.theorem:
            errors.append(
                f"{rel_path}: status 'proved' requires non-empty bindings.theorem"
            )

    # 4. Verify Inward CommonMark Structure using MarkdownEngine
    try:
        engine = MarkdownEngine()
        ast = engine.parse(body)
        # Verify body is not trivially empty
        if not body.strip():
            errors.append(f"{rel_path}: CommonMark body is empty")
    except Exception as e:
        errors.append(f"{rel_path}: MarkdownEngine failed to parse body: {e}")

    # 5. Check structural expectations in CommonMark body
    if "## Hot Lookup Table" not in body:
        errors.append(f"{rel_path}: Missing '## Hot Lookup Table' section")

    if "## 1. Synthetic Context" not in body and "## 1." not in body:
        errors.append(f"{rel_path}: Missing '## 1. Synthetic Context & Historical Expectation' section")

    if "## 2. Realization Fact" not in body and "## 2." not in body:
        errors.append(f"{rel_path}: Missing '## 2. Realization Fact & Algebraic Derivation' section")

    return errors


def main() -> int:
    repo_root = Path("/data/lean-work/realizations")
    facts_dir = repo_root / "Ledger" / "facts"

    if not facts_dir.exists():
        print(f"Directory {facts_dir} does not exist.")
        return 1

    card_paths = sorted(facts_dir.glob("*.md"))
    print(f"Scanning {len(card_paths)} fact card(s) in {facts_dir.relative_to(repo_root)}...")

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

    print("\nLedger Verification PASSED: All fact cards satisfy schema and lifecycle invariants.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
