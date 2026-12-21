---
uri: realizations.docs/adr-009
title: "ADR-009: Strictly Constructive Parametric Projective Algebra & Hickey–Tellman Naming"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: accepted
updated: 2026-12-20
tags:
  - adr
  - constructive
  - lawful-field
  - grassmann
  - desargues
  - pappus
  - fano
  - naming
---

# ADR-009: Strictly Constructive Parametric Projective Algebra & Hickey–Tellman Naming

## Context

Following Milestone 4 ([ADR-008](ADR-008-coordinatization-conics-and-multi-kernel-replay.md)), a codebase review identified three structural limitations:
1. **Monomorphic `F3` Proof Duplication:** `Proofs/F3{Field,Det3,Collinear,Cramer,Fano}.lean` (~450 lines) hardcoded ring laws, determinant identities, Cramer's rule, and `FanoAxiom` specifically to `F3`, while `F2ProjectivePlane` and `F3ProjectivePlane` relied on finite `by decide` enumeration (taking `1,874ms` inside `lean4lean` and not scaling to `F5` or infinite fields).
2. **Accidental `Classical.choice` Leakage:** Two isolated locations (`F3Cramer.lean`'s `by_cases hc : @collinear` and `SpecSoundness.lean`'s `beq_iff_eq` on `Nat`, which resolved via `Nat.instLawfulEqOrd`) injected `Classical.choice` into an otherwise constructive proof base.
3. **Compressed / Ambiguous Vocabulary:** `Point3`/`Line3`, `ProjPoint`/`ProjLine`, `dot3`, `det3`, and `smul3` leaked ambient dimension (`3`) and Euclidean vector-calculus metaphors (`dot`, `Vec3`) into a metric-free projective plane formalization.

We also evaluated adopting Lean `v4.36.0`'s `Init.Grind.Ring.Field` (`grind`) vs. staying strictly constructive. Inspection of `Init/Grind/Ring/{Basic,Field}.lean` confirmed that `Lean.Grind.Field` is inherently classical (`Classical.propDecidable`), requires ~15 extra operational instances (`NatCast`, `IntCast`, `SMul`, `HPow`, `Inv`), assumes commutativity (blocking future non-commutative division rings such as $\mathbb{H}_{\mathbb{Q}}$), and expands the 6-kernel NDJSON export surface.

---

## Decision

### 1. Strict Constructive Core (`0 Classical.choice`, `grind` Reserved for Later)
- Adopted **Stance A (Strictly Constructive Core)**: all core mathematical proofs in `Proofs/` are proved constructively over `DecidableEq`, `@[simp]`, and `Std.Associative`/`Std.Commutative` (`ac_rfl`), reserving `grind` for later evaluation only if future heavy conic/`PGL(3, F)` polynomial algebra warrants a dedicated classical tier.
- Tightened [`Verify/AxiomAudit.lean`](../../Verify/AxiomAudit.lean) to **`allowedAxioms := [``propext, ``Quot.sound]`** (`0 Classical.choice`), mechanically enforcing constructivity across all 4 core libraries and `Verify.Solution`.
- Replaced `beq_iff_eq` on `Nat` in [`Proofs/SpecSoundness.lean`](../../Proofs/SpecSoundness.lean) with direct `Nat.eq_of_beq_eq_true`, eliminating the final hidden `Classical.choice` dependency.

### 2. Semple & Kneebone / Hickey–Tellman Vocabulary Alignment
Replaced compressed/arity-leaking names across the codebase with natural, narrow, domain-faithful terms:
- **Layer 1c (Frame Presentation):** `Point3` / `Line3` → **`PointCoordinates` / `LineCoordinates`** (raw unnormalized triples in a chosen frame).
- **Layer 3 (Geometric Entity):** `ProjPoint` / `ProjLine` → **`HomogeneousPoint` / `HomogeneousLine`** (canonical proportionality-class representatives in $\mathbb{P}^2(F)$).
- **Layer 3 (Metric-Free Exterior Algebra):** `dot3` → **`incidencePairing`**, `det3` → **`exteriorBracket`**, `smul3`/`add3`/`sub3` → **`scalePoint` / `addPoints` / `subtractPoints`**, plus **`grassmann_contraction`** ($\iota_l(u \wedge v) = \langle u, l \rangle v - \langle v, l \rangle u$) and **`grassmann_plucker_syzygy`**.

### 3. Constructive `LawfulField` & Universal Parametric Projective Theorems (`Proofs/Algebra/`, `Proofs/Projective/`)
- Added [`Proofs/Algebra/LawfulField.lean`](../../Proofs/Algebra/LawfulField.lean), [`FieldLemmas.lean`](../../Proofs/Algebra/FieldLemmas.lean), and [`FiniteFields.lean`](../../Proofs/Algebra/FiniteFields.lean): operational/lawful split with constructive reflection bridge `LawfulField.ofCheckLaws`, giving 1-line certified instances for **`F2`, `F3`, and `F5`**.
- Built the metric-free constructive projective stack in `Proofs/Projective/` (`Pairing`, `Exterior`, `Contraction`, `CanonicalProps`, `Syzygy`, `Collinear`, `Plane`, `FanoDiagonals`, `FanoCharTwo`, `FanoChar`, `LineBasis`, `DesarguesHelpers`, `DesarguesDegenerate`, `Desargues`, `PappusHelpers`, `Pappus` — every file strictly `≤ 100` lines):
  1. **Parametric `ProjectivePlane`:** single coherent `instance [LawfulField F] : ProjectivePlane (HomogeneousPoint F) (HomogeneousLine F)` via `grassmann_contraction` and duality transport (retiring finite `by decide` enumeration on `F3` and certifying $\mathbb{P}^2(\mathbb{F}_5)$ immediately, while retaining `f2SpecProjectivePlane` to keep `SpecSoundness` actively tested).
  2. **Complete Two-Sided Fano Characterization:** `fano_iff_characteristic_ne_two : FanoAxiom (HomogeneousPoint F) (HomogeneousLine F) ↔ (1 + 1 : F) ≠ 0`, retiring all 5 monomorphic `Proofs/F3*.lean` files.
  3. **Universal Constructive Desargues's Theorem:** `desargues_of_field : DesarguesAxiom (HomogeneousPoint F) (HomogeneousLine F)` (handling all 6 degenerate center-at-vertex cases and the generic scaled-difference case `p' + q' + r' = 0`).
  4. **Universal Constructive Pappus's Theorem:** `pappus_of_field : PappusAxiom (HomogeneousPoint F) (HomogeneousLine F)` in projective basis `(O = l ∩ m, a₁, b₁)` where `r' = q' - p'` identically, explicitly isolating `LawfulField.mul_comm` as the load-bearing axiom.
- Expanded frozen public contracts (`Verify/{Challenge,Solution,Comparator}.lean` & `scripts/verify_multikernel.sh`) from 11 to **14 contracts** (12 `Prop` bindings checked by `Comparator`), adding `F5ProjectivePlaneContract`, `DesarguesUniversalContract`, and `PappusUniversalContract`.

---

## Consequences

- **Strictly Constructive Foundation:** All 736 audited declarations across `Theory`, `Spec`, `Realizations`, `Proofs`, and `Verify.Solution` clear all 6 independent kernels with exact axiom footprint **`[propext, Quot.sound]`** (`0 Classical.choice`).
- **Smaller & Faster 6-Kernel Replay:** Replacing finite `by decide` proofs with parametric algebraic proofs shrank the exported NDJSON closure from 2,200 declarations (9.4 MB) to **1,210 declarations (6.3 MB)** across 14 contracts, eliminated `Lean.Syntax` modelling in `con-leche`/`con-ron`, and cut 6-kernel replay time by ~4–5×.
- **Ready for P2–P5:** `LawfulField` + `PointCoordinates`/`HomogeneousPoint` + universal Desargues/Pappus set a clean foundation for bundled `IncidencePlane` (P2), non-commutative / infinite G-DRT models ($\mathbb{Q}$, $\mathbb{H}_{\mathbb{Q}}$, Moulton plane in P3), and synthetic conics/polarities (P4).
