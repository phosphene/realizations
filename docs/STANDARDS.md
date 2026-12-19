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
  - batteries
  - zero-mathlib
---

# Lean 4 Engineering & Design for Testability (DFT) Standards

> This document codifies the engineering rules, naming conventions, and Design for Testability (DFT) patterns enforced across `phosphene/realizations`.

---

## 1. Core Architecture Principles

### 1.1 The Logic-Only Constraint (Zero Mathlib)
* **Dependencies:** Strictly `Init` and `Batteries`.
* **Rationale:** Mathlib introduces hundreds of thousands of lines into the Trusted Computing Base (TCB), slow compilation cycles, and upstream churn. `realizations` builds self-contained, hermetic foundations from first principles.

### 1.2 Layer 1 Computable Isolation
* Computational data structures (`Point3`, `Line3`, `F2`, `F3`) and algebraic operations must live in pure `Type`, completely isolated from `Prop` proofs and tactics.
* Operational algorithms must never depend on non-computable definitions (`noncomputable`) or classical choice escapes (`Classical.choice`).

### 1.3 Extrinsic Contracts Over Intrinsic Dependent Types
* Prefer simple, unindexed data structures paired with explicit validator functions over heavily indexed dependent types that require proof terms inside constructors.
* Example: Use raw `Point3 F` records with computable normalizers `Point3.normalize` and zero tests `isNonZero`, rather than quotient types that break runtime execution.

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
* Seamless compatibility with property-based testing generators and shrinkers.

### 2.2 Computational Reflection Bridges
* Complex algebraic laws (associativity, commutativity, distributivity, field inverses) on finite structures must be verified by finite exhaustive reflection:
  ```lean
  def checkLaws : Bool := ...
  #guard checkLaws = true
  ```
* This turns runtime assertions into zero-overhead compile-time kernel checks without requiring long manual tactic scripts for finite universes.

---

## 3. Formatting, Naming & Linting

* **Imports Lead the File:** `import Batteries` must strictly lead the file before any module docstring or declaration.
* **CamelCase for Types:** `Point3`, `Line3`, `F2`, `ComputableField`.
* **camelCase for Terms & Functions:** `incidentBool`, `join`, `meet`, `isParallel`.
* **Namespacing:** All codebase definitions reside under `Realizations.`, `Theory.`, `UnitTests.`, or `Proofs.`.
* **Axiom Audit Standard:** Before closing any theorem, verify `#print axioms <name>` to ensure zero `sorryAx` and zero non-standard axioms.
