---
uri: realizations.docs/testing-dft
title: "Design for Testability (DFT) & 5-Tier Test Pyramid Specification"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: living
updated: 2026-12-21
tags:
  - dft
  - test-pyramid
  - unit-tests
  - plausible
  - falsification
  - verification-guided-development
  - lean4
---

# Design for Testability (DFT) & 5-Tier Test Pyramid

> This document specifies the **5-tier Lean 4 DFT Test Pyramid**, the **test-first development cadence**, the **runner topology (`lake test`, `RealizationsUnitTests`, `RealizationsVerify`)**, and the **milestone roadmap** for `phosphene/realizations`.

---

## 1. The Two Halves of DFT

Following the Phosphene DFT doctrine (`phosphene/exact`, `phosphene/quantale`, `phosphene/monoidal`) and AWS Cedar's Verification-Guided Development (VGD), **Design for Testability (DFT)** is not an afterthought appended after theorem proving—it consists of two coupled invariants:

1. **Design *for* Testability (Intrinsic Structure):** Every carrier, operation, and theorem signature is engineered so its claims can be evaluated, falsified, and audited in sub-second time:
   * Pure `Init` core (`Theory/`, `Realizations/`, `Proofs/`) with zero external dependencies and `≤ 100`-line micro-modules.
   * 100% computable Layer 1 carriers (`0 noncomputable`) deriving `DecidableEq`, `Repr`, `Inhabited`.
   * Computable canonical subtypes (`HomogeneousPoint F`, `HomogeneousLine F`) rather than runtime-blocking quotients (`Quotient`) or opaque `Classical.choose` witnesses.
2. **The 5-Tier Test Pyramid (Layered Verification):** Verification scales from a wide, sub-second base of static audits and primitive unit tests, through randomized property testing and active falsification, to Ledger-bound touchstones, formal kernel proofs, and independent multi-kernel replay at the apex.

---

## 2. The 5-Tier Lean 4 DFT Test Pyramid

```text
                           /\
                          /  \   Tier 5 — Kernel Proofs, Contracts & Multi-Kernel Apex
                         /    \  (Proofs/, Verify/Challenge+Solution, AxiomAudit, planned lean4export/nanoda)
                        /──────\
                       /        \  Tier 4 — End-to-End Geometric Touchstones (Ledger-Bound)
                      /          \ (UnitTests/Touchstones/: CHAR-001, CHAR-002, DESCENT-001, COORD-001)
                     /────────────\
                    /              \  Tier 3 — Generative Properties & Active Falsification (Plausible)
                   /                \ (UnitTests/Properties/ + Falsification/: Seam 2 cross-checks & counterexamples)
                  /──────────────────\
                 /                    \  Tier 2 — Fine-Grained Unit Tests & Exhaustive Oracles (#guard + Runtime)
                /                      \ (UnitTests/Unit/: every field op, normalize, join/meet, affine round-trips)
               /────────────────────────\
              /                          \  Tier 1 — Static Structural, Lint & Snapshot Guards (Compile-Time)
             /____________________________\ (Hygiene <=100 lines, ModuleGraph, warningAsError, Batteries Lint,
                                             #guard_msgs / fail_if_success negative API guards)
```

### Tier-by-Tier Contract & Failure-Mode Matrix

| Tier | Module Location | Status | Reality Checked | Failure Modes Caught |
| :--- | :--- | :--- | :--- | :--- |
| **Tier 1: Static, Lint & Snapshot Guards** | `Verify/{Hygiene,ModuleGraph,Lint}.lean`, `UnitTests/Snapshots.lean`, `lakefile.toml` | Implemented (`Hygiene`, `ModuleGraph` + 2D Modularity, `Lint` + `unusedArguments`, `Snapshots`, `warningAsError`) | Structural, modularity & elaboration integrity | Layer violations (`Theory` ⊥ `Spec` ⊥ `Realizations`), external deps leaking into core, files `> 100` lines, internal barrel imports, DAG depth regressions, unused arguments, bad `simp` normal forms, accidental API breakage |
| **Tier 2: Unit & Exhaustive Oracles** | `UnitTests/Unit/{Fields,Projective,Affine}.lean` (+ `Canonical.lean` in M2) | Implemented for `F2`, `F3`, `F5` (`Canonical` in M2) | Atomic operational correctness | Primitive edge cases: `0⁻¹ = 0`, `a / 0 = 0`, `normalize ⟨0,0,0⟩ = none`, scaling invariance, degenerate `join p p = ⟨0,0,0⟩`, `toAffine`/`toProjective` round-trips, ideal-point `none`, incidence degree $q + 1$ |
| **Tier 3: Generative Properties & Active Falsification** | `UnitTests/Properties/{Harness,Generators,IncidenceProps,AffineAndFanoProps,ConfigurationProps,Falsification}.lean` (`Plausible`) | Implemented (18 positive suites + 7 active falsification suites) | Seam 2 algorithmic-vs-relational equivalence & sharpness | Cross-product `join`/`meet`/`isParallel` drifting from exhaustive relational filtering over `F2`/`F3`/`F5`; Pappus/Desargues configuration regressions; false strengthenings (must actively yield counterexamples: zero triple, raw scaling collision, Fano in `F2`, parallel lines in affine chart, ideal points, exterior conic lines) |
| **Tier 4: End-to-End Touchstones** | `UnitTests/GeometryCases.lean` + `Ledger/facts/*.md` | Implemented (`CHAR-001`, `CHAR-002`, `DESCENT-001`, `F2`/`F3`/`F5` counts) | Classical geometric configurations & regression lock | Mis-specified synthetic/realization semantics on multi-step configurations (complete quadrangles, affine parallel pencils, Desargues/Pappus); frontmatter/binding drift via `scripts/verify_ledger.py` |
| **Tier 5: Kernel Proofs, Contracts & Multi-Kernel Apex** | `Proofs/`, `Verify/{AxiomAudit,Challenge,Solution}.lean`, planned `lean4export`/`nanoda`/`lean4lean` | In-tree `AxiomAudit` & `Challenge`/`Solution` implemented; canonical `ProjectivePlane` bridge (M2), synthetic duality/Playfair (M3), multi-kernel replay (M4) | Universal logical soundness & zero single-kernel trust | Hidden axioms, `sorryAx`, `native_decide` (`Lean.ofReduceBool`), `noncomputable` leaks in `Realizations/`, vacuous definitions (guarded by `CounterModels.lean`), single-kernel bugs |

---

## 3. The Test-First DFT Development Loop

Every new carrier, geometric construction, or synthetic conjecture follows a strict bottom-up cadence—never writing general proofs before the base of the pyramid validates the definitions:

```text
1. Design Computable Carrier / Signature (<= 100 lines, pure Init, DecidableEq + Repr)
       │
       ▼
2. Tier 2 Unit Tests + Tier 3 Plausible Properties & Negative Falsification
       │   (Falsify false strengthenings; verify Seam 2 cross-checks in milliseconds)
       ▼
3. Tier 4 Ledger Card & Touchstone Binding (`collected -> minimized -> formalized_test`)
       │
       ▼
4. Tier 5 Kernel Proof, Counter-Model & Contract Binding (`formalized_test -> proved`)
       │
       ▼
5. Tier 1 Static Audits & Snapshot Lock (`Hygiene`, `ModuleGraph`, `Lint`, `#guard_msgs`)
```

---

## 4. Runner Topology: Unified `lake test` + Focused Executables

To combine AWS Cedar's clean separation of concerns (`CedarUnitTests` vs. comparator/audit gate) with the single-command developer experience of `phosphene/exact` and `phosphene/quantale`, `realizations` uses a **two-executable + unified `@[test_driver]` topology**:

| Command | Tiers Covered | Purpose |
| :--- | :--- | :--- |
| `lake exe RealizationsUnitTests` | **Tiers 2, 3, 4** | Standalone executable oracle: unit suites, `Plausible` property & falsification suites, and Ledger-bound geometric touchstones. |
| `lake exe RealizationsVerify` | **Tiers 1, 5** | Standalone verification & audit gate: `Hygiene` (`≤ 100` lines), `ModuleGraph` (pure-`Init` core & Layer 1 disjointness), `Lint`, `AxiomAudit` (zero `sorryAx` + hard `Realizations` computability), and `Challenge`/`Solution` contracts. |
| `lake test` | **Tiers 1 → 5** | Unified `@[test_driver]` (`TestDriver.lean` / `RealizationsTestSuite`) running the entire pyramid bottom-to-top in one offline command (1-to-1 parity with GitHub Actions CI). |
| `python3 scripts/verify_ledger.py` | **Ledger Invariants** | Validates `Ledger/facts/*.md` frontmatter (`extra="forbid"`), CommonMark structure, and resolves every `bindings.unit_test` / `bindings.theorem` to an actual Lean declaration. |

---

## 5. Test-First Execution Roadmap (Milestones 1–4)

Development builds the pyramid **from the base upward**:

### Milestone 1 — Build the Pyramid Base (Tiers 1–3) *(Implemented)*
* Decompose `UnitTests/` into:
  * `UnitTests/Unit/{Fields,Projective,Affine}.lean`: Fine-grained unit tests and edge cases for every primitive operation in `Realizations/` (plus incidence degree $q + 1$ checks).
  * `UnitTests/Touchstones/GeometryCases.lean`: Existing Ledger-bound geometric touchstones (preserving `UnitTests.GeometryCases.*` bindings or updating cards atomically).
  * `UnitTests/Properties.lean` & `UnitTests/Falsification.lean`: Add `Plausible v4.36.0` strictly isolated to `UnitTests/` (enforced by `Verify/ModuleGraph.lean`); add `Realizations/FiniteFields/F5.lean` ($\mathbb{P}^2(\mathbb{F}_5)$: 31 points/lines); cross-check fast algebraic `join`/`meet`/`isParallel` against exhaustive relational filtering (Seam 2) and require active counterexample discovery on false strengthenings.
  * `UnitTests/Snapshots.lean`: `#guard_msgs` and `fail_if_success` negative guards.
* Add `Verify/Lint.lean` (Batteries static linters over `Theory`, `Realizations`, `Proofs`) and wire a unified `@[test_driver]` (`lake test`).

### Milestone 2 — Top-Level `Spec/`, Canonical Bridge & Certified `ProjectivePlane` Instances (Tiers 2 → 5) *(Implemented)*
* Elevated **`Spec/`** (`Spec/Incidence.lean`, `Spec/Hierarchy.lean`, `Spec/Checks.lean`) to a top-level Lake library (pure `Init`, `≤ 100` lines, `0 noncomputable`), enforcing three-way Layer 1 disjointness (`Theory` ⊥ `Spec` ⊥ `Realizations`) in `Verify/ModuleGraph.lean`.
* Added proof-free `Realizations/Canonical.lean` (`isCanonicalPoint`, `isCanonicalLine`, `canonicalJoin`, `canonicalMeet`, `dualPoint`, `dualLine`), upgraded `UnitTests/Properties/GeometryProps.lean` to direct AWS Cedar differential testing (`Realizations == Spec`), and added `UnitTests/Unit/SpecAndCanonical.lean`.
* Built `Proofs/Canonical.lean` (extrinsic subtypes), `Proofs/SpecSoundness.lean` (`Spec → Theory` reflection bridge), certified `ProjectivePlane` instances for `F2` and `F3` (`Proofs/F2ProjectivePlane.lean`, `Proofs/F3ProjectivePlane.lean`), `Proofs/CounterModels.lean`, and anti-vacuity contracts in `Verify/Challenge.lean` / `Verify/Solution.lean`.

### Milestone 3 — Purely Synthetic Duality, Playfair's Axiom, Two-Sided Fano Independence & Ledger Promotion (Tiers 4 → 5) *(Implemented)*
* Proved general synthetic duality (`Proofs/Duality.lean`: `dualProjectivePlane : [ProjectivePlane Point Line] → ProjectivePlane Line Point`) and synthetic Playfair's axiom (`Proofs/AffineDescent.lean`) purely from the 3 incidence axioms (zero coordinates, zero `Classical.choice`).
* Added `Theory/Configurations.lean` (`FanoAxiom`), proved `¬ FanoAxiom (HomogeneousPoint F2) (HomogeneousLine F2)` (`CHAR-001`) and universal `FanoAxiom (HomogeneousPoint F3) (HomogeneousLine F3)` (`CHAR-002`) via projective Cramer & multilinear `det3`, proved `Proofs/F2AffineDescent.lean` (`DESCENT-001`), added the orphan-module barrel audit in `Verify/Hygiene.lean`, upgraded `Verify/Challenge.lean` to 8 frozen contracts, and promoted all 3 Ledger cards from `formalized_test` → `proved`.

### Milestone 4 — Coordinatization Configurations, Ideal-Element Conics & 6-Kernel Replay Apex (Tier 5+) *(Implemented)*
* Added open-world `Theory/{Desargues,Pappus}.lean`, purely synthetic `Proofs/DesarguesDual.lean`, sovereign `Spec/Configurations.lean`, `Realizations/Conic.lean` (unit conic & $\mathbb{F}_5$ circular points at infinity), and Tier 2/3/4 tests including zero-discard `Plausible` Pappus/Desargues generators and exterior-line falsification.
* Promoted `COORD-001` (`Proofs/Coordinatization.lean`) and `IDEAL-001` (`Proofs/IdealConic.lean`) to `status: proved`, completing all 4 Ledger schema categories.
* Added `Verify/Comparator.lean`, expanded the frozen contract boundary, and wired 6-kernel independent replay (`scripts/verify_multikernel.sh`: `leanexport` + `lake check --from-export=... --paranoid` across Lean default, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) into `.github/workflows/ci.yml` as CI Gate 3.

### P1 Redesign & 2D Modularity Cleanup *(Implemented)*
* **Strictly Constructive Parametric Projective Algebra ([ADR-009](records/ADR-009-constructive-parametric-projective-algebra.md)):** Aligned domain naming (`PointCoordinates`/`LineCoordinates` + `HomogeneousPoint`/`HomogeneousLine`), built constructive `LawfulField` & metric-free Grassmann exterior algebra, proved parametric `ProjectivePlane`, complete `fano_iff_characteristic_ne_two`, and universal constructive `desargues_of_field` & `pappus_of_field`, expanded to 14 frozen contracts (12 `Prop` comparator bindings), and tightened `Verify/AxiomAudit.lean` to `[propext, Quot.sound]` (**zero `Classical.choice`** across all 6 kernels).
* **2D Modularity & Build Hygiene:** Eliminated internal barrel imports, flattened `Proofs/Projective/` horizontally via thin sibling `MeetScaling.lean` (`Realizations` depth `5 → 3`, `Proofs` depth `16 → 10` total / `13 → 9` intra), split `GeometryProps.lean` into `IncidenceProps.lean` & `AffineAndFanoProps.lean`, enforced 2D modularity budgets in `Verify/ModuleGraph.lean`, and enabled Batteries `unusedArguments` across all four core libraries in `Verify/Lint.lean`.

---

## 6. Active CI Gates (`.github/workflows/ci.yml`)

| Gate | Command | What It Enforces |
| :--- | :--- | :--- |
| **Gate 1: Strict Build** | `lake build Theory Spec Realizations Proofs Verify UnitTests RealizationsUnitTests RealizationsVerify RealizationsMultiKernel RealizationsTestSuite` | Clean compilation of all libraries and executables under `warningAsError = true` and `autoImplicit = false`. |
| **Gate 2: 5-Tier DFT Pyramid** | `lake test` | Tier 1 (`Hygiene` `≤ 160` lines + barrel completeness, `ModuleGraph` layer purity + public/total 2D modularity budgets, Batteries `Lint` incl. `unusedArguments`, `#guard_msgs` snapshots), Tier 2 unit oracles, Tier 3 `Plausible` differential & falsification suites, Tier 4 Ledger touchstones, and Tier 5 constructive `AxiomAudit` (`0 Classical.choice`, `0 noncomputable` in `Spec`/`Realizations`), `Comparator`, `LedgerAudit` (kernel-resolved `Proofs` & `UnitTests` bindings), and frozen contracts. |
| **Gate 3: 6-Kernel Replay** | `lake exe RealizationsMultiKernel` | Native Lean executable dynamically discovering every theorem in `Verify.Solution`, exporting its transitive closure via `leanexport`, and replaying inside `bwrap` via `lake check --from-export=... --paranoid` across Lean default, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, and `con-ron` (`Uses axioms: propext, Quot.sound`). |
| **Gate 4: Ledger Markdown Audit** | `python3 scripts/verify_ledger.py` | Pure Markdown & YAML frontmatter schema validation (`extra="forbid"`, Hot Lookup Tables, Phosphene AST when installed; zero Lean regex parsing). |
