---
uri: realizations.docs/records/adr-013
title: "ADR-013: Rational Moulton Plane ℳ(ℚ) & Complete Two-Sided Syntactic Independence of Desargues's Axiom"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: accepted
date: 2026-12-22
tags:
  - adr
  - moulton-plane
  - non-desarguesian
  - syntactic-independence
  - ordered-rationals
  - constructivity
  - coord-002
---

# ADR-013: Rational Moulton Plane $\mathcal{M}(\mathbb{Q})$ & Complete Two-Sided Syntactic Independence of Desargues's Axiom

## Context

Through `ADR-012`, `FanoAxiom` and `Polarity.IsOvalConic` achieved complete two-sided syntactic independence, while `DesarguesAxiom` remained one-sided (proved universally on $\mathbb{P}^2(\mathbb{F}_3)$, $\mathbb{P}^2(\mathbb{F}_5)$, and $\mathbb{P}^2(\mathbb{Q})$, with no non-Desarguesian model). As designed in [MOULTON_PLANE_DESIGN.md](../MOULTON_PLANE_DESIGN.md), constructing the Rational Moulton Plane $\mathcal{M}(\mathbb{Q})$ closes this gap without altering `Theory/` or `Proofs/Projective/*`, directly validating both `ADR-010` (`structure`-over-`class` bundled `IncidenceStructure`) and `ADR-012` (ordered `Rational`).

## Decision

### 1. Plain-Data Projective Completion (`Realizations/Moulton.lean`, depth `2/3`)
* Added proof-free, `0 noncomputable` inductive carriers `MoultonPoint` (`affine`, `idealSlope`, `idealVertical`) and `MoultonLine` (`sloped`, `vertical`, `lineAtInfinity`) with zero quotienting, total refraction evaluator `moultonEval` (factor $k = 2$ for $m < 0 \land x > 0$), decidable `moultonIncidentBool`, `moultonJoin`, `moultonMeet`, and `isReduced`.

### 2. Constructive Order on `ReducedRational` (`Proofs/Algebra/RationalOrder.lean`)
* Defined cross-multiplication order predicates `ratLt` / `ratLe` bridged directly to `Rational.{ltBool, leBool}` (`0 Classical.choice`, using `Decidable.byContradiction` and pure `Init` `Int` order laws).
* Kept `import Proofs.Algebra.Rational` private inside the `module` header so `Proofs.Algebra.RationalOrder` stays at public DAG depth `3`, preserving the global `Proofs` public depth ceiling (`5/5`).

### 3. Two-Warp Constructive Plane Proof & 7-Point Desargues Refutation (`Proofs/Moulton/`)
* Stratified into cohesive `module` files with small, flat helpers (zero `if ... else if ... else` ladders):
  * `Proofs/Moulton/Warp.lean` (Sub-Layer P1): `MoultonPointQ`, `MoultonLineQ`, `moultonIncidenceQ`, strictly increasing warps $\psi(x)$ & $\chi(m)$, and sign-matching division lemma.
  * `Proofs/Moulton/JoinMeet.lean` (Sub-Layer P2): `unique_join_affine_lt` and `unique_meet_sloped_ne` with zero straddling-axis case explosion.
  * `Proofs/Moulton/Plane.lean` (Sub-Layer P3): constructive `moultonIncidenceQ_isProjectivePlane : IsProjectivePlane moultonIncidenceQ`.
  * `Proofs/Moulton/NonDesargues.lean` (Sub-Layer P3 + Transfer): `moultonCollineation` transporting `IsProjectivePlane` onto the `Proofs`-free `moultonIncidence` contract carrier, plus `moultonIncidence_not_desargues : ¬ DesarguesAxiom moultonIncidence` via the 7-point integer affine-translate witness ($T_1 = \{(-2,0), (-1,1), (-2,2)\}$, $T_2 = \{(0,0), (1,1), (0,2)\}$, $o = \texttt{idealSlope } 0$, parallel meets $p = \texttt{idealSlope } 1, r = \texttt{idealVertical} \in H_\infty$, refracted meet $q = (-4, 4) \notin H_\infty$).

### 4. Ledger Promotion, Frozen Contract 16 & Infinite-Carrier DRT
* Promoted `Ledger/facts/COORD-002-moulton-desargues-independence.md` to `proved` (6 kernel-checked Ledger cards), bound to `Proofs.Moulton.moultonIncidence_not_desargues` and `UnitTests.GeometryCases.moulton_desargues_counterexample`.
* Added frozen Contract 16 (`DesarguesIndependenceContract`, 18 total contracts, 16 comparator `Prop` bindings) to `Verify/{Challenge,Solution,Comparator,Main}.lean` and `TestDriver.lean`.
* Added Tier 2 `#guard` & unit tests (`UnitTests/Unit/Moulton.lean`), Tier 3a bounded-rational `Plausible` PBT (`UnitTests/Properties/MoultonProps.lean`), Tier 3b active falsification of Euclidean collinearity on bent Moulton lines (`UnitTests/Properties/Falsification.lean`), and Tier 4 touchstone (`UnitTests/GeometryCases.lean`).

## Verification

* `lake test` (all 5 Phosphene DFT tiers): **PASSED** (`0 Classical.choice`, `0 sorryAx`, `0 noncomputable` across `Theory`, `Spec`, `Realizations`, `Proofs`, `Verify.Solution`; all 67 core leaf modules cleanly under the generous `≤ 350`-line anti-monolith guardrail; `Realizations` `3/3`, `Proofs` total `10/10` / intra `9/9` / public `5/5`; 6 kernel-checked Ledger cards; 16 comparator bindings; 18 contracts).
* `lake exe RealizationsMultiKernel --no-sandbox`: auto-discovered all **18** contracts (`254,175` NDJSON lines, `2,540` declarations); all **6 independent kernels** accepted cleanly (`Uses axioms: propext, Quot.sound`).
