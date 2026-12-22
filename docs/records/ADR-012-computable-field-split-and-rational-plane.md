---
uri: realizations.docs/records/adr-012
title: "ADR-012: ComputableField Split, Plain-Data Rational & Infinite Projective Plane ℙ²(ℚ)"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: accepted
date: 2026-12-22
tags:
  - adr
  - rational-plane
  - infinite-models
  - constructivity
  - collineation-transfer
  - bounded-drt
---

# ADR-012: ComputableField Split, Plain-Data Rational & Infinite Projective Plane $\mathbb{P}^2(\mathbb{Q})$

## Context

Through `ADR-011`, every certified coordinate model in `phosphene/realizations` lived over a finite Galois field ($\mathbb{F}_2$, $\mathbb{F}_3$, $\mathbb{F}_5$). Because `Realizations.ComputableField` bundled finite enumeration (`all : List F`, `char : Nat`, `checkLaws`), no infinite field could inhabit the algebraic coordinate pipeline without splitting finiteness from field operations. As designed in [RATIONAL_PLANE_DESIGN.md](../RATIONAL_PLANE_DESIGN.md), crossing the finite-to-infinite boundary into $\mathbb{P}^2(\mathbb{Q})$ tests whether our parametric `LawfulField` geometry (`Proofs/Projective/*`) is genuinely carrier-size agnostic.

## Decision

### 1. Orthogonal Field Split & Finite Plane Isolation (`Realizations/`)
* Extracted infinite-capable `ComputableField` into `Realizations/Field.lean` (DAG depth `0`) and defined `FiniteComputableField extends ComputableField` (carrying `all`, `char`, `checkLaws`) in `Realizations/FiniteFields/Class.lean`.
* Isolated finite enumeration (`allPoints`, `allLines`) into `Realizations/FinitePlane.lean` so `Realizations/ProjectivePlane.lean` imports strictly `Realizations.Field` (depth `1`) and `Realizations` preserves its `3/3` DAG ceiling.

### 2. Plain-Data `Rational` & Constructive Extrinsic `ReducedRational` (`0 Classical.choice`)
* Added `Realizations/Rational.lean` adhering strictly to the Plain-Data Law: flat `structure Rational (num : Int) (den : Nat)` with zero `Prop` fields, zero proofs, `0 noncomputable`, total `mkNormalized` via `Nat.gcd`, decidable `isReduced`, total field operations (`inv 0 = 0`), and order predicates `leBool`/`ltBool` preparing ordered/Moulton geometry.
* Certified extrinsic `ReducedRational := { q : Rational // Rational.isReduced q = true }` constructively in pure Lean 4 `Init` across two cohesive modules (`≤ 160` lines each):
  * `Proofs/Algebra/RationalCore.lean`: `isReduced_mkNormalized`, `mkNormalized_cross_mul`, `eq_iff_cross_mul`, `ComputableField ReducedRational`, and denominator-clearing helpers.
  * `Proofs/Algebra/Rational.lean`: fraction-representation invariant `Rep x n d := x.num * d = n * x.den`, yielding a compact, cold-readable constructive `LawfulField ReducedRational` and `two_ne_zero_rat : (1 + 1 : ReducedRational) ≠ 0`.
* **Constructivity Audits (Lean `v4.36.0` `Init` catches):** `Verify.AxiomAudit` caught two subtle `Classical.choice` leaks in Lean 4 `Init`—`Int.instBEq` (`n == 0`) and `Int.natCast_ne_zero`. Replacing them with `decide (n = 0)` (`Int.decEq`) and `Int.ofNat.inj` kept all `Realizations` and `Proofs` strictly constructive (`Uses axioms: propext, Quot.sound`).

### 3. Synthetic Collineation Transport & Infinite $\mathbb{P}^2(\mathbb{Q})$ Harvest
* Added coordinate-free `Proofs/CollineationTransfer.lean` proving `FanoAxiom`, `DesarguesAxiom`, `PappusAxiom`, `Polarity`, and `IsOvalConic` are invariant under any `Collineation I J`.
* Harvested all five universal theorems on infinite $\mathbb{P}^2(\mathbb{Q})$ in `Proofs/RationalPlane.lean` **without modifying a single line of `Proofs/Projective/*`**:
  1. `IsProjectivePlane rationalIncidence`
  2. `FanoAxiom rationalIncidence` ($\operatorname{char}(\mathbb{Q}) = 0 \ne 2$)
  3. `DesarguesAxiom rationalIncidence`
  4. `PappusAxiom rationalIncidence`
  5. Von Staudt `Polarity` realizing `unitConicBool` with `IsOvalConic`
  and transported them via `rationalCollineation` onto the `Proofs`-free `rationalIncidence` carrier at the frozen `Verify/Challenge.lean` boundary.

### 4. Infinite-Carrier DRT & Frozen Contract 15
* Added Tier 2 `#guard` and Pythagorean unit-conic / von Staudt tangent oracles (`UnitTests/Unit/Rational.lean`), Tier 3a bounded-rational `Plausible` property tests (`UnitTests/Properties/RationalProps.lean`), and Tier 3b active falsification of raw `Rational` (`UnitTests/Properties/Falsification.lean`).
* Added `RationalPlaneUniversalContract` to `Verify/{Challenge,Solution,Comparator,Main}.lean` and `TestDriver.lean` (17 frozen contracts, 15 comparator `Prop` bindings). `lake exe RealizationsMultiKernel` auto-discovered all 17 contracts with zero edits.

## Verification

* `lake test` (all 5 Phosphene DFT tiers): **PASSED** (`0 Classical.choice`, `0 sorryAx`, `0 noncomputable` in `Theory`/`Spec`/`Realizations`/`Proofs`, all 61 core leaf modules `≤ 160` lines, `Realizations` DAG `3/3`, `Proofs` total `10/10` / intra `9/9` / public `5/5`).
* `lake exe RealizationsMultiKernel --no-sandbox`: auto-discovered all **17** contracts (`228,560` NDJSON lines, `2,280` declarations); all **6 independent kernels** (`lean --paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, default Lean kernel) accepted cleanly (`Uses axioms: propext, Quot.sound`).
