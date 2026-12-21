---
uri: realizations.docs/records/adr-010
title: "ADR-010: Bundled IncidenceStructure, Extrinsic IsProjectivePlane, Lean 4 Module System & Legibility Laws"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: accepted
date: 2026-12-21
tags:
  - adr
  - architecture
  - bundled-structure
  - module-system
  - legibility-laws
  - lean4
---

# ADR-010: Bundled `IncidenceStructure`, Extrinsic `IsProjectivePlane`, Lean 4 `module` System & Legibility Laws

## Context

Following P1 (`ADR-009`) and the 2D Modularity cleanup, two architectural tensions remained:

1. **Typeclass Friction on Geometric Structures:** `Theory.Incidence.IncidenceStructure` and `ProjectivePlane` were declared as unbundled `class`es (`class ProjectivePlane (Point Line : Type)`). That assumed global typeclass coherence per carrier pair, forcing `@collinear Point Line I`, `@concurrent`, `@[instance_reducible] def dualIncidenceStructure`, anonymous dictionaries (`⟨fun l p => I.incident p l⟩`), and existential boilerplate (`∃ pp : ProjectivePlane ..., ∀ p l, pp.incident p l ↔ ...`) across `Theory/`, `Proofs/`, and `Verify/Challenge.lean`. It also obstructed future geometries sharing a point carrier (such as Moulton vs. Euclidean on $\mathbb{Q}^2$) or self-dual polarities (`Point = Line`).
2. **Transitive Proof Leakage & Rigid Line Slicing:** Every `import` in `Proofs/` was public and transitive, leaking internal Grassmann/scaling helpers into downstream modules and forcing rebuilds on proof-body edits. Meanwhile, a rigid `≤ 100`-line hard cap occasionally forced cramped single-line tactic packing (`let Δ := ...; let α := ...`) that degraded static readability.

## Decision

### 1. Option B: Plain-Data Bundled `IncidenceStructure` + Extrinsic `IsProjectivePlane I : Prop`
* Replaced unbundled `class IncidenceStructure` / `class ProjectivePlane` in `Theory/Incidence.lean` with:
  * `structure IncidenceStructure` (`Point : Type`, `Line : Type`, `incident : Point → Line → Prop`) — pure data and relation with zero entangled axiom proofs, `I.dual` definitionally involutive (`I.dual.dual = I` by `rfl`), and `I.concurrent := I.dual.collinear`.
  * `structure IsProjectivePlane (I : IncidenceStructure) : Prop` — extrinsic `Prop` certificate for the three projective plane axioms.
* Dropped the redundant `ProjectiveDuality` wrapper class in `Theory/Duality.lean`; synthetic duality is now `dual_isProjectivePlane : IsProjectivePlane I → IsProjectivePlane I.dual`.
* Reserved `class` strictly for globally coherent algebraic carriers (`ComputableField`, `LawfulField`) and Lean built-ins (`DecidableEq`, `Repr`, `Inhabited`).
* Eliminated all existential contract wrappers in `Verify/Challenge.lean`: realization contracts now state exact propositions directly over reducible `homogeneousIncidence F` and `rawCoordinatesIncidence F`.

### 2. Sebastian Ullrich's Lean 4 `module` System Across the Thinking Core & Contracts
* Migrated all core libraries (`Theory/`, `Spec/`, `Realizations/`, `Proofs/`) and frozen contracts (`Verify/Challenge.lean`, `Verify/Solution.lean`) to Lean 4's `module` system:
  * `Theory/`, `Spec/`, and `Realizations/` use `@[expose] public section` so synthetic predicates and plain-data computational operations remain transparent to `unfold`, `rfl`, `decide`, and `Plausible`.
  * `Proofs/` uses `public import` strictly for exported signature types and **private `import`** for internal proof helpers (`FieldLemmas`, `Pairing`, `Exterior`, `Contraction`, `Syzygy`, `Collinear`, `MeetScaling`, `LineBasis`, `DesarguesHelpers`, `DesarguesDegenerate`, `PappusHelpers`, `FanoDiagonals`, `FanoCharTwo`).
  * `Verify/Solution.lean` publicly imports only `Verify.Challenge` and keeps all `Proofs.*` dependencies as private `import`s.
* Upgraded `Verify/AxiomAudit.lean`, `Verify/ModuleGraph.lean`, `Verify/Hygiene.lean`, and `Verify/Comparator.lean` to pass `importAll := true` so audits inspect full `.olean.private` proof bodies and private imports.
* Upgraded `Verify/ModuleGraph.lean` to enforce **both** total and **public interface** DAG depth ceilings (`Proofs` public interface DAG depth dropped from `10` → `5`, and `4` for public theorem leaves).

### 3. Native Lean Trust Harness (Zero Shell Scripts, Zero Python Lean Parsing)
* Retired `scripts/verify_multikernel.sh` in favor of native compiled `Verify/MultiKernel.lean` (`lake exe RealizationsMultiKernel`), which dynamically discovers every theorem under `Verify.Solution.*` directly from the compiled environment (`importAll := true`)—eliminating hardcoded contract lists and POSIX shell fragility.
* Added `Verify/LedgerAudit.lean` inside `lake test` (`TestDriver.lean` & `Verify/Main.lean`) to kernel-resolve `Ledger/facts/*.md` `bindings.theorem` and `bindings.unit_test` directly against compiled `Proofs` and `UnitTests` environments (`env.find?`). Stripped all `.lean` regex scanning from `scripts/verify_ledger.py` so Python audits Markdown and YAML frontmatter strictly.

### 4. Cohesive Sizing & Four Legibility Laws
* Calibrated `Verify/Hygiene.lean`'s hard line ceiling from `100` to `160` lines (retaining `~100` as a soft cohesion guideline) so proofs read cleanly on a static page without cramped semicolon packing.
* Codified the **Two-Plane Mental Model** (**Thinking Core** vs. **Trust Harness**) and **Four Legibility Laws** (Cold-Read, Plain-Data, Zero-Magic, Returnability-Before-Generality) in `docs/STANDARDS.md` and `README.md`.

## Empirical Verification

* `lake build` (all 326 jobs under `warningAsError = true`, `autoImplicit = false`) and `lake test` (all 5 Phosphene DFT tiers + kernel-resolved Ledger bindings): **PASSED** (`0 Classical.choice`, `0 sorryAx`, `0 noncomputable` in `Spec` & `Realizations`, `Proofs` public DAG depth `5/5`, total `10/10`, 0 internal barrels).
* `lake exe RealizationsMultiKernel --no-sandbox`: dynamically discovered all 14 contracts in `Verify.Solution`; all **6 independent kernels** (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `Lean default`) accepted (`Uses axioms: propext, Quot.sound`), with a smaller NDJSON export (`124,559` lines vs. `127,599` prior) from eliminating typeclass/existential overhead.
* **Negative Soundness Mutation Check:** Temporarily injecting `sorry` inside `Proofs/Projective/Desargues.lean`'s `.olean.private` proof body was caught by **both** `Verify.AxiomAudit` (`EXIT 1`, citing `desargues_of_field`, `desargues_f3`, `desargues_f5` via `sorryAx`) **and** 6-kernel replay (`EXIT 1`, rejected by `nanoda`, `con-leche`, and `con-ron`), confirming zero blind spots under `.olean.private`.
