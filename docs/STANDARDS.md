---
uri: realizations.docs/standards
title: "Lean 4 Engineering & Design for Testability (DFT) Standards"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: living
updated: 2026-12-19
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
* **Core Libraries (`Theory/`, `Realizations/`, `Proofs/`):** Strictly Lean 4 core (`Init`) only—zero Mathlib, zero Batteries, zero Plausible, zero Aesop.
* **Test & Audit Layers (`UnitTests/`, `Verify/`):** `Batteries` (and planned `Plausible`) are isolated strictly to `UnitTests/` and `Verify/`.
* **Rationale:** Keeping core mathematical definitions and proofs dependency-free minimizes the Trusted Computing Base (TCB), preserves sub-second builds, and matches the Phosphene core-purity standard established in `phosphene/exact`. Enforced mechanically via a kernel `ModuleGraph` audit (`env.allImportedModuleNames`).

### 1.2 Layer 1 Computable Isolation
* Computational data structures (`PointCoordinates`, `LineCoordinates`, `F2`, `F3`, canonical projective carriers) and algebraic operations in `Realizations/` must live in pure `Type`, completely isolated from `Prop` proofs and tactics.
* Operational definitions in `Realizations/` must have **zero `noncomputable` declarations** and zero classical choice escapes (`Classical.choice`).

### 1.3 Extrinsic Contracts & Computable Canonical Carriers
* Avoid quotient types (`Quot` / `Quotient`) in Layer 1 operational code—quotients obstruct runtime execution and native `DecidableEq`.
* Prefer simple unindexed records (`PointCoordinates F`, `LineCoordinates F`) for raw coordinate arithmetic, paired with a **computable canonical subtype** (e.g., `{ p : PointCoordinates F // normalize p = some p }`) when bridging to synthetic `Theory/` classes (`ProjectivePlane`) where equality must coincide with projective equivalence.

### 1.4 Micro-Module Line Budget (`≤ 100` Lines)
* Every `.lean` source file in core modules (`Theory/`, `Realizations/`, `Proofs/`) must stay within a **`≤ 100`-line cap** (mechanically enforced by `Verify/Hygiene.lean` in `lake exe RealizationsVerify`).
* Large algebraic or proof modules must be decomposed cleanly into focused submodules (e.g., `Realizations/FiniteFields/Class.lean`, `F2.lean`, `F3.lean`).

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
* Every declaration in `Theory/`, `Realizations/`, `Proofs/`, and `Verify/Solution.lean` must depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx` and zero `Lean.ofReduceBool` (`native_decide`).

---

## 3. Formatting, Naming & Linting

* **Imports Lead the File:** Module imports strictly lead the file before any module docstring or declaration (no unused imports—in particular, no `import Batteries` in `Theory/`, `Realizations/`, or `Proofs/`).
* **Typeclass Bundling:** Prefer `extends` or bundled operational classes over repeating long lists of unbundled typeclass parameters across every downstream signature.
* **CamelCase for Types:** `PointCoordinates`, `LineCoordinates`, `F2`, `ComputableField`, `ProjectivePlane`.
* **camelCase for Terms & Functions:** `incidentBool`, `join`, `meet`, `isParallel`.
* **Namespacing:** All codebase definitions reside under `Realizations.`, `Theory.`, `UnitTests.`, `Proofs.`, or `Verify.`.
* **Axiom Audit Standard:** Before closing any theorem, verify zero `sorryAx` and approved axiom footprint via `lake exe RealizationsVerify` (or `#print axioms <name>`).
