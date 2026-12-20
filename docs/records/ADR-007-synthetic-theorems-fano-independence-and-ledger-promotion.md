---
uri: realizations.docs.records/adr-007
title: "ADR-007: Purely Synthetic Duality & Playfair, Two-Sided Fano Independence, and Ledger Promotion"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: accepted
date: 2026-12-19
tags:
  - adr
  - duality
  - playfair
  - fano-axiom
  - syntactic-independence
  - ledger-promotion
  - orphan-audit
---

# ADR-007: Purely Synthetic Duality & Playfair, Two-Sided Fano Independence, and Ledger Promotion

## Context
With the 5-tier Phosphene DFT Test Pyramid (Milestone 1) and top-level sovereign `Spec/` + certified `F2`/`F3` `ProjectivePlane` instances (Milestone 2) in place, Milestone 3 set out to:
1. Deliver universal, coordinate-free synthetic theorems (`Proofs/Duality.lean`, `Proofs/AffineDescent.lean`) with zero `Realizations` imports and zero `Classical.choice`.
2. Establish **complete two-sided syntactic independence** of Fano's axiom ($\Sigma_{\text{Proj}} \nvdash \varphi_{\text{Fano}}$ and $\Sigma_{\text{Proj}} \nvdash \neg\varphi_{\text{Fano}}$) rather than merely a one-sided single-quadrangle separation.
3. Promote all three seed Ledger cards (`CHAR-001`, `CHAR-002`, `DESCENT-001`) from `formalized_test` to `proved` with verified Lean declaration bindings.
4. Close the barrel-orphan loophole where an unimported `.lean` file on disk could silently dodge `ModuleGraph`, `Lint`, and `AxiomAudit`.

## Decision
1. **Purely Synthetic Theorems (`Proofs/Duality.lean`, `Proofs/AffineDescent.lean`):**
   * Proved `dualProjectivePlane : [ProjectivePlane Point Line] → ProjectivePlane Line Point` constructively from the four cyclic sides `AB, BC, CD, DA` of any primal quadrangle (zero coordinates, zero `Classical.choice`).
   * Proved `playfair_unique_parallel`, parallelism equivalence (`parallel_refl/symm/trans`), and `parallel_disjoint_or_eq` over any `Theory.Hierarchy.AffineDescent`, then instantiated `Proofs/F2AffineDescent.lean` (`DESCENT-001`).
2. **Open-World `Theory/Configurations.lean` & Universal Fano Proof (Option B):**
   * Added relational `IsCompleteQuadrangle`, `IsDiagonalTriple`, and `FanoAxiom` as additive open-world predicates in `Theory/Configurations.lean`.
   * Proved `¬ FanoAxiom (ProjPoint F2) (ProjLine F2)` (`CHAR-001`) and universal `FanoAxiom (ProjPoint F3) (ProjLine F3)` (`CHAR-002`) constructively via multilinear 3×3 determinant algebra (`F3Field`, `F3Det3`, `F3Collinear`), projective Cramer's identity (`F3Cramer`), and the closed-form diagonal determinant $\det(P', Q', R') = -2\alpha\beta\gamma\Delta \equiv \alpha\beta\gamma\Delta \neq 0 \pmod 3$ (`F3Fano`, zero $13^4$ brute force).
   * Retired legacy raw-coordinate `Proofs/F2Realization.lean` (moving the 168-quadrangle exhaustive Fano refutation into Tier 2 `UnitTests/Unit/SpecAndCanonical.lean`).
3. **Orphan-Module Barrel Audit & Expanded Frozen Contracts:**
   * Upgraded `Verify/Hygiene.lean` to verify every `.lean` file on disk under `Theory/`, `Spec/`, `Realizations/`, and `Proofs/` is reachable from its root barrel (`Theory.lean`, `Spec.lean`, `Realizations.lean`, `Proofs.lean`).
   * Upgraded `Verify/Challenge.lean` & `Verify/Solution.lean` to 8 frozen contracts covering purely synthetic duality, synthetic Playfair's axiom, bilinear `F2`/`F3` soundness, raw `Point3` sharpness, and two-sided Fano independence.
4. **Ledger Promotion (`formalized_test` → `proved`):**
   * Promoted `CHAR-001`, `CHAR-002`, and `DESCENT-001` to `status: proved` with live-verified Lean theorem bindings.

## Consequences
* All 29 core modules (`Theory`: 4, `Spec`: 3, `Realizations`: 8, `Proofs`: 14) remain `≤ 100` lines, pure `Init`, orphan-free, and lint-clean.
* 600 compiled declarations verified with 0 forbidden axioms and 0 `noncomputable` across the entire workspace.
