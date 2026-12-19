---
uri: realizations.docs.records/adr-006
title: "ADR-006: Top-Level Sovereign Spec/ Library & Certified Soundness Bridge"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: accepted
date: 2026-12-19
tags:
  - adr
  - spec
  - aws-cedar
  - soundness
  - reflection
  - counter-models
---

# ADR-006: Top-Level Sovereign `Spec/` Library & Certified Soundness Bridge

## Context
During the design of Milestone 2 (connecting `Realizations/` to `Theory.Incidence.ProjectivePlane`), two architectural insights emerged directly from AWS Cedar (`cedar-lean`) design standards:
1. **Top-Level Sovereignty of `Spec/`:** In AWS Cedar, `Cedar/Spec/` is a top-level, human-auditable, proof-free executable reference specification—never buried inside an axiomatic module (`Theory/`) and never conflated with concrete algebraic implementations (`Realizations/`). Earlier in `realizations`, `UnitTests/Properties/GeometryProps.lean` had to define private ad-hoc relational join/meet helpers because no top-level executable `Spec/` library existed.
2. **Proof-Free Layer 1 vs. Proof-Carrying Layer 3 (`Cedar/Spec/` vs. `Cedar/Thm/`):** Embedding proof fields (`hCanon : isCanonicalPoint p = true`) inside `Realizations/` would violate both Cedar's proof-free `Spec/` rule and our own Layer 1 rule ("zero tactics/proofs in `Realizations/`"). Extrinsic canonical subtypes belong strictly in `Proofs/` (`Cedar/Thm/`) and frozen contracts (`Verify/Challenge.lean`).

## Decision
1. **Top-Level `Spec/` Library (Layer 1b — Sovereign Executable Reference Spec):**
   * Added top-level Lake library `Spec` (`Spec.lean`, `Spec/Incidence.lean`, `Spec/Hierarchy.lean`, `Spec/Checks.lean`), pure Lean 4 `Init`, `≤ 100` lines each, zero coordinates, zero proofs/tactics, `0 noncomputable` (hard-enforced by `Verify/AxiomAudit.lean`).
   * Enforced **three-way Layer 1 disjointness** (`Theory` $\perp$ `Spec` $\perp$ `Realizations`) in `Verify/ModuleGraph.lean` and static linting in `Verify/Lint.lean`.
2. **Proof-Free `Realizations/Canonical.lean` (Layer 1c):**
   * Added pure `Bool`/`Option` predicates and operations (`isCanonicalPoint`, `isCanonicalLine`, `normalizeLine`, `canonicalJoin`, `canonicalMeet`, `dualPoint`, `dualLine`) with zero `Prop` fields or proof terms.
   * Upgraded `UnitTests/Properties/GeometryProps.lean` to cross-test `Realizations` directly against top-level `Spec` ($\mathrm{Eval}_{\text{Realizations}} = \mathrm{Eval}_{\text{Spec}}$).
3. **Certified `Spec → Theory` Soundness Bridge & Sharpness Counter-Models (`Proofs/`):**
   * Placed canonical subtypes `ProjPoint F` / `ProjLine F` strictly in `Proofs/Canonical.lean`.
   * Proved generic constructive reflection `Proofs/SpecSoundness.lean` (`toProjectivePlane : Spec.FiniteIncidence → Theory.Incidence.ProjectivePlane`) with zero `Classical.choice`.
   * Instantiated certified `ProjectivePlane (ProjPoint F2) (ProjLine F2)` (`Proofs/F2ProjectivePlane.lean`) and `ProjectivePlane (ProjPoint F3) (ProjLine F3)` (`Proofs/F3ProjectivePlane.lean`).
   * Proved `Proofs/CounterModels.lean` (`rawPoint3F2_not_projectivePlane`, `rawPoint3F3_not_projectivePlane`) certifying why canonicalization is necessary.
   * Upgraded `Verify/Challenge.lean` & `Verify/Solution.lean` with anti-vacuity contracts pinned to bilinear `incidentBool`.

## Consequences
* `realizations` now has a genuine top-level `Spec/` boundary faithful to AWS Cedar, an exact differential testing seam (`Realizations == Spec`), and certified machine-checked `ProjectivePlane` instances for $\mathbb{P}^2(\mathbb{F}_2)$ and $\mathbb{P}^2(\mathbb{F}_3)$ with 518 audited declarations, 0 forbidden axioms, and 0 `noncomputable` across the entire workspace.
