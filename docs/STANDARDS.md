---
uri: realizations.docs/standards
title: "Lean 4 Engineering & Design for Testability (DFT) Standards"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: living
updated: 2026-12-21
tags:
  - lean4
  - standards
  - dft
  - style-guide
  - zero-mathlib
  - pure-init
---

# Lean 4 Engineering & Design for Testability (DFT) Standards

> This document codifies the engineering rules, dependency boundaries, micro-module budgets, naming conventions, and Design for Testability (DFT) patterns enforced across `phosphene/realizations`.

---

## 1. Core Architecture Principles

### 1.1 Pure `Init` Core & Isolated Test/Audit Dependencies (Zero Mathlib)
* **Core Libraries (`Theory/`, `Spec/`, `Realizations/`, `Proofs/`):** Strictly Lean 4 core (`Init`) only—zero Mathlib, zero Batteries, zero Plausible, zero Aesop.
* **Test & Audit Layers (`UnitTests/`, `Verify/`):** `Batteries` and `Plausible` are isolated strictly to `UnitTests/` and `Verify/`.
* **Rationale:** Keeping core mathematical definitions and proofs dependency-free minimizes the Trusted Computing Base (TCB), preserves sub-second builds, and matches the Phosphene core-purity standard established in `phosphene/exact`. Enforced mechanically via a kernel `ModuleGraph` audit (`env.allImportedModuleNames`).

### 1.2 Layer 1 Computable Isolation
* Computational data structures (`PointCoordinates`, `LineCoordinates`, `F2`, `F3`, canonical projective carriers) and algebraic operations in `Realizations/` must live in pure `Type`, completely isolated from `Prop` proofs and tactics.
* Operational definitions in `Realizations/` must have **zero `noncomputable` declarations** and zero classical choice escapes (`Classical.choice`).

### 1.3 Extrinsic Contracts & Computable Canonical Carriers
* Avoid quotient types (`Quot` / `Quotient`) in Layer 1 operational code—quotients obstruct runtime execution and native `DecidableEq`.
* Prefer simple unindexed records (`PointCoordinates F`, `LineCoordinates F`) for raw coordinate arithmetic, paired with a **computable canonical subtype** (e.g., `{ p : PointCoordinates F // normalize p = some p }`) when bridging to synthetic `Theory/` classes (`ProjectivePlane`) where equality must coincide with projective equivalence.

### 1.4 Modularity Ethos, Decomposition & Lean 4 `module` Separation
Modularity is a design ethos rather than an arbitrary line-count target: overly tight mechanical line caps induce horizontal tactic packing (`;`, `<;> first | ...`) that harms legibility. Core libraries (`Theory/`, `Spec/`, `Realizations/`, `Proofs/`) therefore combine **structural mechanical gates** with a **decomposition ethos**:
* **Decomposition & Legibility Ethos:** Prefer small, single-purpose lemmas and definitions (~5–25 lines), shallow nesting, **no `if ... else if ... else` ladders** (use pattern matching, early inline discharge, or small helper lemmas instead), and named intermediate steps rather than long chains of reasoning. Give proofs vertical breathing room—never compress horizontally to beat a line counter.
* **Generous Anti-Monolith Guardrail (`Verify/Hygiene.lean`):** Core files have a generous **`≤ 350`-line** guardrail acting purely as a refactor signal against monolithic sprawl, never as a tight guillotine. Every file must remain reachable from its library root barrel (zero orphan modules).
* **Zero Internal Barrel Imports (`Verify/ModuleGraph.lean`):** No leaf core module may import a root barrel (`Theory`, `Spec`, `Realizations`, `Proofs`) or a subdirectory barrel (e.g., `Realizations.FiniteFields`, `Proofs.Algebra`, `Proofs.Projective`, `Proofs.Moulton`). Only root barrels aggregate subdirectory barrels.
* **Lean 4 `module` Public/Private Separation:** Core libraries declare `module` from day one (`public import` strictly for exported signature types; private `import` for proof helpers so proof bodies stay in `.olean.private` without polluting downstream `simp` sets or triggering rebuild cascades).
* **Per-Library Import DAG Depth Ceilings (`Verify/ModuleGraph.lean`):** Longest directed core import chains are bounded in **both** total and public interface graphs:
  * `Theory`: total `≤ 1`, public `≤ 1`
  * `Spec`: total `≤ 1`, public `≤ 1`
  * `Realizations`: total `≤ 3`, public `≤ 3`
  * `Proofs`: total `≤ 10` (intra `≤ 9`), **public interface `≤ 5`**
* **Naming Discipline:** Never compress domain names—preserve full natural-language / Semple & Kneebone terminology (`PointCoordinates`, `HomogeneousPoint`, `incidencePairing`, `exteriorBracket`).

### 1.5 Four Legibility Laws (Pre-Flight Audit Compass)
Every module and design proposal is audited against four laws before coding begins:
1. **The Cold-Read Law (Static-Page Test):** An informed reader must be able to follow a file's mathematical move from its text and direct imports alone, without stepping through Infoview or hunting down transitive barrels.
2. **The Plain-Data Law (Extrinsic Invariant Test):** Keep executable data structures and geometric carriers (`PointCoordinates`, `LineCoordinates`, `IncidenceStructure`) flat, simply typed, and proof-free; state relational invariants (`IsProjectivePlane`, `LawfulField`) extrinsically.
3. **The Zero-Magic Law (Locality & Hygiene Test):** Reserve `class` strictly for globally coherent algebraic carriers (`ComputableField`, `LawfulField`) and Lean built-ins (`DecidableEq`, `Repr`, `Inhabited`); represent geometric structures (`IncidenceStructure`, `AffineDescent`) as explicit bundled `structure` values with zero invisible global instances (`autoImplicit = false`, private proof imports).
4. **The Returnability-Before-Generality Law (Kneebone Test):** Introduce a general axiom, abstraction, or new realization only when a concrete geometric boundary demands it—keeping `Spec/` deliberately thin and Lean declarations as the single source of truth over Markdown inventories.

---

## 2. Design for Testability (DFT) Rules

### 2.1 Derived Instances for Mechanized Falsification
Every carrier type must derive:
```lean
deriving DecidableEq, Repr, Inhabited
```
This enables:
* Structural equality checks in native compiled code (`==`).
* Human-readable diagnostics and test runner outputs (`repr`).
* Seamless compatibility with property-based testing generators and shrinkers (`Plausible`).

### 2.2 Computational Reflection Bridges
* Algebraic laws (associativity, commutativity, distributivity, field inverses) on finite structures must be verified generically via finite exhaustive reflection:
  ```lean
  def checkLaws (F : Type) [ComputableField F] : Bool := ...
  #guard checkLaws F2 = true
  ```
* This turns runtime assertions into zero-overhead compile-time kernel checks without duplicating law checkers per field.

### 2.3 The 5-Tier Test Pyramid & Native Kernel Audits
* Every feature follows the test-first 5-tier DFT Test Pyramid specified in [`docs/TESTING_DFT.md`](TESTING_DFT.md): **Tier 1** Static/Lint/Snapshots → **Tier 2** Fine-Grained Unit & Exhaustive Oracles → **Tier 3** `Plausible` Properties & Active Falsification → **Tier 4** Ledger-Bound Touchstones → **Tier 5** Kernel Proofs, Contracts & Multi-Kernel Replay.
* Prefer compiled Lean audits (`Hygiene`, `ModuleGraph`, `Lint`, `AxiomAudit`, `-DwarningAsError=true`) and native `lake test` / `lake exe` drivers over regex/shell `grep` checks.
* Every declaration in `Theory/`, `Spec/`, `Realizations/`, `Proofs/`, and `Verify/Solution.lean` must depend strictly on `[propext, Quot.sound]` (**zero `Classical.choice`**, zero `sorryAx`, zero `Lean.ofReduceBool` / `native_decide`).

---

## 3. Formatting, Naming & Linting

* **Imports Lead the File:** Module imports strictly lead the file before any module docstring or declaration (no unused imports—in particular, no `import Batteries` in `Theory/`, `Realizations/`, or `Proofs/`).
* **Structure Over Class:** Represent geometric objects as explicit bundled `structure` values (`IncidenceStructure`, `AffineDescent`) with extrinsic `Prop` axiom certificates (`IsProjectivePlane`), reserving `class` strictly for globally coherent algebraic carriers (`ComputableField`, `LawfulField`) and Lean built-ins.
* **CamelCase for Types:** `PointCoordinates`, `LineCoordinates`, `F2`, `ComputableField`, `ProjectivePlane`.
* **camelCase for Terms & Functions:** `incidentBool`, `join`, `meet`, `isParallel`.
* **Namespacing:** All codebase definitions reside under `Realizations.`, `Theory.`, `UnitTests.`, `Proofs.`, or `Verify.`.
* **Internal `Proofs.*` Three-Layer Discipline:** Theorem proving and refactoring inside `Proofs/` follows [`docs/PROOF_ARCHITECTURE.md`](PROOF_ARCHITECTURE.md) (Sub-Layer P1 representation/terminating `@[simp]` normal forms → Sub-Layer P2 computable single-responsibility constructors & `Incident` API → Sub-Layer P3 plumbing-free domain theorems, with zero `Classical.choice`).
* **Axiom Audit Standard:** Before closing any theorem, verify zero `sorryAx` and approved axiom footprint via `lake exe RealizationsVerify` (or `#print axioms <name>`).
