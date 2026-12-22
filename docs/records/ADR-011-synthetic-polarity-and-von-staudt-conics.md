---
uri: realizations.docs/records/adr-011
title: "ADR-011: Synthetic Collineations, Polarities & Von Staudt Conics"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: accepted
date: 2026-12-21
tags:
  - adr
  - synthetic-geometry
  - polarity
  - von-staudt-conic
  - collineation
  - characteristic-bifurcation
---

# ADR-011: Synthetic Collineations, Polarities & Von Staudt Conics

## Context

Following `ADR-010` (bundled `IncidenceStructure` with definitional duality `I.dual.dual = I`), `IDEAL-001` (unit conic $x^2 + y^2 - z^2 = 0$ in $\mathbb{P}^2(\mathbb{F}_5)$) remained the only Ledger category grounded solely in `Spec/` and `Realizations/` with no synthetic counterpart in `Theory/`. Rescuing conics from Kneebone's *"dressing-room"* requires formulating projective transformations and conics synthetically before realizing them in coordinates.

## Decision

### 1. Coordinate-Free Transformations & Von Staudt Conics (`Theory/Polarity.lean`)
* Defined `Collineation I J` (incidence isomorphism between bundled `IncidenceStructure`s with `id`, `symm`, `comp`), `Correlation I := Collineation I I.dual`, and `Polarity I` (`polar`, `pole`, involutions, and La Hire's `reciprocity`).
* Defined the **von Staudt conic** purely from incidence: `isAbsolutePoint p := I.incident p (π.polar p)`, `isAbsoluteLine l := I.incident (π.pole l) l`, constructive synthetic tangents (`IsTangentLine`), and the open-world oval property (`IsOvalConic`: no three distinct absolute points collinear).

### 2. Purely Synthetic Polarity Theorems (`Proofs/Polarity.lean`, `0 Classical.choice`)
* Proved `collineation_isProjectivePlane` (projective plane invariance under collineation), `conjugatePoints_symm`, `conjugateLines_symm`, `polar_eq_join_of_conjugate`, and **unconditional von Staudt tangent uniqueness** (`polar_absolute_disjoint` & `polar_isTangentLine`): in *every* projective plane with *any* polarity (no coordinates, no `Fano`, no `Classical.choice`), the polar of an absolute point meets the von Staudt conic at no other point.

### 3. Parametric Diagonal Polarity & Characteristic Bifurcation (`Proofs/Projective/{UnitPolarity,UnitConicOval}.lean`)
* Added proof-free canonical polarity maps `unitPolarLine` / `unitPolePoint` to `Realizations/Conic.lean` (Plain-Data Law) and lifted them into parametric `unitPolarity F : Polarity (homogeneousIncidence F)` over every `[LawfulField F]`.
* **`unitPolarity_absolute_iff_unitConic`:** Proved `(unitPolarity F).isAbsolutePoint p ↔ unitConicBool p.val = true` for every `[LawfulField F]`, directly anchoring `IDEAL-001` in synthetic `Theory/Polarity.lean`.
* **Two-Sided Independence of `IsOvalConic`:**
  * `unitPolarity_isOvalConic`: for every `[LawfulField F]` with `1 + 1 ≠ 0`, quadratic expansion of a collinear triple yields conjugacy and invokes our synthetic `polar_absolute_disjoint` for a direct contradiction.
  * `unitPolarity_not_oval_of_char_two`: when `1 + 1 = 0`, `[1:1:0]`, `[1:0:1]`, `[0:1:1]` are three collinear absolute points on `[1:1:1]`.

### 4. Trust Harness Integration
* Added Tier 2 `#guard` & unit tests (`UnitTests/Unit/Configurations.lean`) and Tier 3b `Plausible` active falsification of `IsOvalConic` in $\mathbb{P}^2(\mathbb{F}_2)$ (`UnitTests/Properties/Falsification.lean`).
* Added `SyntheticPolarityTangentContract` and `VonStaudtConicBifurcationContract` to `Verify/Challenge.lean`, `Verify/Solution.lean`, and `Verify/Comparator.lean`. `lake exe RealizationsMultiKernel` automatically discovered all 16 contracts with zero manual changes.

## Verification

* `lake build` (338/338 jobs) & `lake test` (all 5 Phosphene DFT tiers + kernel Ledger bindings): **PASSED** (`0 Classical.choice`, `0 sorryAx`, `0 noncomputable` in `Spec`/`Realizations`, `Theory` DAG depth `1/1`, `Proofs` public DAG depth `5/5`).
* `lake exe RealizationsMultiKernel --no-sandbox`: dynamically discovered all 16 contracts; all **6 independent kernels** accepted (`Uses axioms: propext, Quot.sound`).
