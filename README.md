# phosphene/realizations

> *"Although the axiomatic form is the proper one in which to present a mathematical theory, we must not lose sight of the fact that an abstract system can only be fully appreciated when seen in relation to a more concrete background... Nothing, in our opinion, could be more undesirable than that this traditionally elegant subject should be allowed to take on the appearance of being merely a dressing-room in which algebra is decked out in geometrical phraseology."*  
> — **J. G. Semple & G. T. Kneebone**, *Algebraic Projective Geometry* (Oxford University Press, 1952)

> *"This book adopts a more syntactic perspective, in which the primary objects of interest are the expressions themselves. From that point of view, formal languages are used to reason and calculate, and what we care about are the rules that govern their proper use... We won't shy away from the use of semantic methods, but our goal is to use semantics to illuminate syntax rather than the other way around."*  
> — **Jeremy Avigad**, *Mathematical Logic and Computation* (Cambridge University Press, 2022)

---

[![Realizations CI](https://github.com/phosphene/realizations/actions/workflows/ci.yml/badge.svg)](https://github.com/phosphene/realizations/actions/workflows/ci.yml)
![Lean 4](https://img.shields.io/badge/Lean_4-v4.36.0-blue.svg)
![Lake](https://img.shields.io/badge/Lake-v5.0.0-blue.svg)
![Dependencies](https://img.shields.io/badge/Core-Pure_Init_(Zero_Mathlib)-success.svg)
![Axioms](https://img.shields.io/badge/Axioms-Constructive_(0_Classical.choice,_0_sorry)-brightgreen.svg)
![Multi-Kernel](https://img.shields.io/badge/Multi--Kernel-6_Independent_Kernels-blueviolet.svg)
![Architecture](https://img.shields.io/badge/Architecture-Verification--Guided_Development_(VGD)-orange.svg)

**`phosphene/realizations`** is a standalone Lean 4 core environment for **verification-guided formal specification, executable mathematical realizations, strictly constructive deductive proofs, and 6-kernel independent replay**.

Operating under the **Open-World Assumption (OWA)**, the workspace decouples coordinate-free synthetic theories (`Theory/`), a sovereign coordinate-free executable reference spec (`Spec/`), and computable algebraic realizations (`Realizations/` — `PointCoordinates` / `LineCoordinates` over finite fields $\mathbb{F}_2$, $\mathbb{F}_3$, $\mathbb{F}_5$), mediates them through an addressable **Geometric Fact Ledger** (`Ledger/`), and bridges them via strictly constructive proofs (`Proofs/`, **`0 Classical.choice`**) audited by 6 independent proof checkers (`Verify/`).

---

## The Core Thesis: Beyond the "Dressing-Room" Fallacy

Formal mathematics often collapses geometry into coordinate algebra from line one, discarding its synthetic incidence-theoretic content. As Semple and Kneebone warned in 1952, this turns geometry into *"a dressing-room in which algebra is decked out in geometrical phraseology."*

`phosphene/realizations` enforces a strict architectural separation between:
1. **The Intrinsic Theory (`Theory/`):** Coordinate-free synthetic structures defined by primitive sorts, incidence relations, and minimal open-world axioms (`ProjectivePlane`, `AffineDescent`, `FanoAxiom`, `DesarguesAxiom`, `PappusAxiom`).
2. **The Sovereign Executable Spec (`Spec/`):** Top-level, coordinate-free, proof-free operational semantics (`FiniteIncidence`, `FiniteAffineDescent`, `checkProjectivePlane`, `checkDesargues`, `checkPappus`, `classifyConicLine`) — the exact AWS Cedar `Cedar/Spec/` counterpart.
3. **The Concrete Realization (`Realizations/`):** Computable, proof-free algebraic coordinate models (`PointCoordinates`, `LineCoordinates`, pure-enum finite fields, Bruhat/Schubert `allPoints`, affine charts, and projective conics) serving as Descartes's *structure-reflecting label systems*.
4. **The Empirical Ground (`Ledger/` & `UnitTests/`):** Concrete finite models ($\mathbb{P}^2(\mathbb{F}_2)$, $\mathbb{P}^2(\mathbb{F}_3)$, $\mathbb{P}^2(\mathbb{F}_5)$), differential `Plausible` tests (`Realizations == Spec`), active counterexample falsification, and versioned fact cards covering all 4 Ledger categories.

---

## Methodological Foundations

The architecture of `realizations` unifies four traditions:

```text
                      ┌───────────────────────────────────────────┐
                      │             JEREMY AVIGAD                 │
                      │  Syntactic Primacy & Formal Metatheory    │
                      └─────────────────────┬─────────────────────┘
                                            │
                                            ▼
┌───────────────────────────┐               │               ┌───────────────────────────┐
│     SEMPLE & KNEEBONE     │◄──────────────┼──────────────►│      AWS CEDAR (VGD)      │
│ Returnable Realizations & │               │               │ Spec-Proof Decoupling &   │
│   Projective Hierarchy    │               │               │ Executable Test Oracles   │
└───────────────────────────┘               ▼               └───────────────────────────┘
                      ┌───────────────────────────────────────────┐
                      │              LEAN 4 CORE                  │
                      │ Pure Init Core (0 Mathlib, 0 Classical,   │
                      │   6-Kernel Independent Replay Apex)       │
                      └───────────────────────────────────────────┘
```

1. **Syntactic Primacy (Jeremy Avigad):** Formal expressions and derivations are first-class finite data structures; semantic models establish consistency, two-sided syntactic independence, and definitional adequacy.
2. **Returnability & Concrete Grounding (Semple & Kneebone):** Axiomatic theories continuously return to concrete realizations (`PointCoordinates` / `HomogeneousPoint`) to be exercised, checked, and appreciated.
3. **Verification-Guided Development (AWS Cedar VGD, adapted to axiomatic theories):** Sovereign `Spec/` is decoupled from `Proofs/` across two complementary seams: (a) differential randomized testing (`Realizations == Spec` in `UnitTests/`), and (b) constructive soundness bridges (`Proofs/`) certifying that realizations satisfy synthetic axioms.
4. **Minimal TCB, Strict Constructivity & 6-Kernel Consensus:** Zero Mathlib dependency. All 52 core modules (`Theory/`, `Spec/`, `Realizations/`, `Proofs/`) target pure Lean 4 `Init`, stay strictly `≤ 100` lines, use **`0 Classical.choice`** (`[propext, Quot.sound]` only), and isolate `Batteries`/`Plausible` strictly to `UnitTests/` and `Verify/`.

---

## Layered Architecture & Import DAG

The repository enforces a unidirectional import DAG across five architectural layers (seven repository components). Arrows indicate `depends on / imports`:

```text
Layer 4:  [ Verify/ ] ──────────────► Theory/, Spec/, Realizations/, Proofs/, Lean, Batteries
                                           ▲      ▲           ▲
Layer 3:  [ Proofs/ ] ─────────────────────┴──────┴───────────┤  (Strictly Constructive: 0 Classical.choice)
                                                  │           │
Layer 2:  [ UnitTests/ ] ─────────────────────────┴───────────┤  (Cedar Differential Seam: Realizations == Spec)
                                                              │
Layer 1:  [ Theory/ ]   ∥   [ Spec/ ]   ∥   [ Realizations/ ]  (three-way disjoint; pure Init)

Layer 0:  [ Ledger/ ]   (CommonMark/YAML empirical corpus; audited against UnitTests/ & Proofs/)
```

### Component Breakdown

| Layer | Directory | Current Files & Scope |
|:---|:---|:---|
| **0. Fact Ledger** | `Ledger/` | Addressable, versioned geometric truth cards across all 4 schema categories (`CHAR-001`, `CHAR-002`, `DESCENT-001`, `COORD-001`, `IDEAL-001`, all `status: proved`), governed by [`Ledger/SCHEMA.md`](Ledger/SCHEMA.md). |
| **1a. Theory** | `Theory/` | Coordinate-free synthetic axioms (`Incidence.lean`, `Duality.lean`, `Hierarchy.lean`, `Configurations.lean`, `Desargues.lean`, `Pappus.lean`). Pure `Init` `Prop` laws; zero coordinates, zero `Spec`. |
| **1b. Spec** | `Spec/` | **Sovereign top-level executable reference spec** (AWS Cedar `Cedar/Spec/` counterpart): coordinate-free `FiniteIncidence`, `FiniteAffineDescent`, `join`/`meet`/`collinear`/`parallel`, `checkProjectivePlane`, and `Configurations.lean` (`checkDesargues`, `checkPappus`, `classifyConicLine`, `conicLineCounts`). Pure `Init`, 0 proofs, `0 noncomputable`. |
| **1c. Realizations** | `Realizations/` | Fast algebraic coordinate frame presentations: pure-enum finite fields (`FiniteFields/{Class,F2,F3,F5}.lean`), `PointCoordinates`/`LineCoordinates` & Bruhat/Schubert `allPoints` (`ProjectivePlane.lean`), proof-free `Canonical.lean`, `AffineChart.lean`, and `Conic.lean` (unit conic & $\mathbb{F}_5$ circular points at infinity). Pure `Init`, 0 proofs, `0 noncomputable`. |
| **2. Unit Tests** | `UnitTests/` | 5-tier DFT executable suites: Tier 1 compile-time `Snapshots.lean`, Tier 2 `Unit/{Fields,Projective,Affine,SpecAndCanonical,Configurations}.lean`, Tier 3 `Plausible` Cedar differential checks (`Realizations == Spec`), zero-discard Desargues/Pappus properties & active falsification, and Tier 4 Ledger-bound `GeometryCases.lean` (8 touchstones). |
| **3. Proofs** | `Proofs/` | Strictly constructive (`0 Classical.choice`, pure `Init`) deductive bridge (`Cedar/Thm/` counterpart): `Algebra/` (`LawfulField`, `FieldLemmas`, `ofCheckLaws` instances for `F2`/`F3`/`F5`), `Projective/` (`HomogeneousPoint`/`HomogeneousLine`, metric-free `incidencePairing`, `exteriorBracket`, `grassmann_contraction`, `grassmann_plucker_syzygy`, parametric `ProjectivePlane`, complete `fano_iff_characteristic_ne_two`, universal `desargues_of_field` & `pappus_of_field`), purely synthetic `Duality`/`DesarguesDual`/`AffineDescent`, `SpecSoundness`, `CounterModels`, `F2AffineDescent`, `Characteristics`, `Coordinatization`, and `IdealConic`. |
| **4. Verification** | `Verify/` | Phosphene DFT native audit suite & 6-kernel apex: `Hygiene.lean` (`≤ 100`-line cap & orphan-module barrel completeness), `ModuleGraph.lean`, `Lint.lean`, `AxiomAudit.lean` (`0 Classical.choice`, `0 sorryAx`, `0 noncomputable` in `Spec` & `Realizations`), `Comparator.lean` (12 `Prop` contract bindings), 14 frozen `Challenge.lean`/`Solution.lean` contracts, and `scripts/verify_multikernel.sh`. |

---

## The Geometric Fact Ledger & 4-Stage Lifecycle

In adherence to the Phosphene Open-World Markdown standard, empirical geometric facts live in `Ledger/facts/*.md`. Every card separates:
* **Outward Envelope (YAML Frontmatter):** Machine-verifiable identity, target model, test bindings, theorem bindings, and literature coordinates.
* **Inward Reality (CommonMark Body):** Mathematical narrative, historical context, derivation, and an in-body **Hot Lookup Table**.

```text
    Stage 1: collected ────────► Stage 2: minimized
                                          │
                                          ▼
       Stage 4: proved ◄──────── Stage 3: formalized_test
```

1. **`collected`:** Informal geometric property recorded from literature (e.g., Semple & Kneebone §2.1).
2. **`minimized`:** Isolated to a minimal coordinate configuration and characteristic dependence.
3. **`formalized_test`:** Bound to an executable touchstone in `UnitTests.GeometryCases` passing in CI.
4. **`proved`:** Bound to a machine-checked theorem in `Proofs.*` with zero unwhitelisted axioms.

---

## Verification Pipeline & Completed Milestones

### Active CI Gates (`.github/workflows/ci.yml`)

```text
Gate 1: lake build Theory Spec Realizations Proofs Verify UnitTests RealizationsUnitTests RealizationsVerify RealizationsTestSuite
   │     • Compiles all 313 build jobs under `warningAsError = true`, `autoImplicit = false`
   │
Gate 2: Unified 5-Tier Phosphene DFT Pyramid (`lake test`)
   │     • Tier 1: Hygiene (`<= 100` lines across all 52 core files + orphan-module barrel audit),
   │       ModuleGraph (3-way Layer 1 disjointness & pure-`Init` core), Batteries Lint, `#guard_msgs` Snapshots
   │     • Tier 2: Fine-grained Unit & Exhaustive Oracles (`F2`/`F3`/`F5` fields, projective, affine, Spec, configs)
   │     • Tier 3: `Plausible` Cedar differential checks (`Realizations == Spec`), zero-discard Desargues/Pappus
   │       properties (18 suites), and active counterexample falsification (7 suites)
   │     • Tier 4: Ledger-bound geometric touchstones (8 suites covering all 4 Ledger categories)
   │     • Tier 5: Strict Constructive AxiomAudit (`0 Classical.choice`, `0 sorryAx`, `0 noncomputable` in
   │       `Spec` & `Realizations`), `Verify/Comparator.lean` (12 `Prop` bindings), & 14 frozen contracts
   │
Gate 3: Independent 6-Kernel Replay (`bash scripts/verify_multikernel.sh`)
   │     • Exports transitive closure of all 14 `Verify.Solution` contracts via `leanexport` (1,210 decls)
   │     • Replays NDJSON export inside `bwrap` sandbox via `lake check --from-export=... --paranoid`
   │       across 6 kernels: Lean default, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`
   │     • Confirms exact constructive axiom footprint: `propext, Quot.sound` (0 `Classical.choice`)
   │
Gate 4: Fact Ledger Schema & Lean Binding Audit (`python3 scripts/verify_ledger.py`)
         • Validates YAML frontmatter (`extra="forbid"`), Hot Lookup Tables, and resolves all 5 cards'
           `bindings.unit_test` / `bindings.theorem` to actual declarations in Lean source
```

### Completed Verification & Deductive Milestones ([`docs/TESTING_DFT.md`](docs/TESTING_DFT.md))
* **Milestone 1 (Pyramid Base — Tiers 1–3):** *Implemented* (`F5`, Tier 1 `Lint` & `Snapshots`, Tier 2 `Unit/*`, Tier 3 `Plausible` `Properties/*` & `Falsification`, unified `lake test`).
* **Milestone 2 (Top-Level `Spec/` & Certified Soundness Bridge — Tiers 2 → 5):** *Implemented* (sovereign top-level `Spec/`, proof-free `Realizations/Canonical.lean`, `Realizations == Spec` differential tests, `Proofs/SpecSoundness.lean`, certified `ProjectivePlane` instances, `Proofs/CounterModels.lean`, and anti-vacuity `Verify/Challenge.lean` contracts).
* **Milestone 3 (Synthetic Theorems, Two-Sided Fano Independence & Ledger Promotion — Tiers 4 → 5):** *Implemented* (purely synthetic `dualProjectivePlane` & `playfair_unique_parallel`, `Theory/Configurations.lean`, orphan-module barrel audit, and `CHAR-001`/`CHAR-002`/`DESCENT-001` promoted to `proved`).
* **Milestone 4 (Coordinatization Configurations, Ideal-Element Conics & 6-Kernel Replay Apex — Tier 5+):** *Implemented* (`Theory/{Desargues,Pappus}.lean`, `Proofs/DesarguesDual.lean`, `Spec/Configurations.lean`, `Realizations/Conic.lean`, `COORD-001`/`IDEAL-001` promoted to `proved`, `Verify/Comparator.lean`, and 6-kernel independent replay via `scripts/verify_multikernel.sh` & CI Gate 3).
* **P1 Redesign (Strictly Constructive Parametric Projective Algebra & Hickey–Tellman Naming — [ADR-009](docs/records/ADR-009-constructive-parametric-projective-algebra.md)):** *Implemented* (`PointCoordinates`/`LineCoordinates` + `HomogeneousPoint`/`HomogeneousLine`, constructive `LawfulField` & Grassmann exterior algebra, parametric `ProjectivePlane` certifying `F2`/`F3`/`F5`, complete `fano_iff_characteristic_ne_two`, universal constructive `desargues_of_field` & `pappus_of_field`, 14 frozen contracts, and strictly `0 Classical.choice` across all 6 independent kernels).

---

## Quickstart & Build Instructions

### Prerequisites
* [Elan](https://github.com/leanprover/elan) (Lean 4 version manager)
* Python 3.10+ (for ledger verification)

### Build & Test Commands

```bash
# 1. Clone repository
git clone https://github.com/phosphene/realizations.git
cd realizations

# 2. Build all libraries and verification executables
lake build Theory Spec Realizations Proofs Verify UnitTests RealizationsUnitTests RealizationsVerify RealizationsTestSuite

# 3. Run the unified 5-tier Phosphene DFT pyramid (Tiers 1–5)
lake test

# 4. Run independent 6-kernel replay on all 14 frozen contracts
bash scripts/verify_multikernel.sh              # Linux / CI (bwrap sandboxed)
bash scripts/verify_multikernel.sh --no-sandbox # macOS local

# 5. Or run standalone executables individually
lake exe RealizationsUnitTests   # Tiers 2–4
lake exe RealizationsVerify      # Tiers 1 & 5

# 6. Run fact ledger schema & Lean binding validator
python3 scripts/verify_ledger.py
```

### Expected Test & Multi-Kernel Output

```text
==================================================================
  phosphene/realizations — Unified 5-Tier Phosphene DFT Pyramid
==================================================================

[Tier 1] Static Hygiene, Orphan Check, ModuleGraph, Lint & Snapshots...
  ✔ Hygiene `Theory`: audited 6 files (valid UTF-8, zero control chars, all <= 100 lines).
  ✔ Hygiene `Spec`: audited 4 files (valid UTF-8, zero control chars, all <= 100 lines).
  ✔ Hygiene `Realizations`: audited 9 files (valid UTF-8, zero control chars, all <= 100 lines).
  ✔ Hygiene `Proofs`: audited 33 files (valid UTF-8, zero control chars, all <= 100 lines).
  ✔ Barrel Completeness: all 52 core files reachable from root barrels.
  ✔ ModuleGraph: three-way Layer 1 disjointness & pure-Init core verified.
  ✔ Batteries Lint & Tier 1 Snapshots: PASSED (compile-time under warningAsError)

[Tiers 2–4] Unit Oracles, Plausible Differential & Falsification, Ledger Touchstones...
  ✔ Tier 2 Unit: Fields, ProjectivePlane, AffineChart, Spec & Canonical, Configurations & Conic
  ✔ Tier 3 Plausible: 18 property suites (Realizations == Spec, Fano, Pappus, Desargues) + 7 active falsifications
  ✔ Tier 4 Touchstones: F2/F3/F5 planes + CHAR-001, CHAR-002, DESCENT-001, COORD-001, IDEAL-001

[Tier 5] Kernel Axiom Audit (0 Classical.choice), Comparator & Public Contracts...
  ✔ Axiom Audit `Theory`: 101 declarations audited (0 forbidden axioms, 0 noncomputable).
  ✔ Axiom Audit `Spec`: 107 declarations audited (0 forbidden axioms, 0 noncomputable).
  ✔ Axiom Audit `Realizations`: 302 declarations audited (0 forbidden axioms, 0 noncomputable).
  ✔ Axiom Audit `Proofs`: 212 declarations audited (0 forbidden axioms, 0 noncomputable).
  ✔ Axiom Audit `Verify.Solution`: 14 declarations audited (0 forbidden axioms, 0 noncomputable).
  ✔ Contract Comparator: verified 12 frozen Challenge/Solution theorem bindings (exact type & safety parity).
  ✔ Contracts 1–14 (Synthetic Duality/Playfair/Desargues, ℙ²(𝔽₂/𝔽₃/𝔽₅), Fano Independence,
    Universal Desargues & Pappus, COORD-001, IDEAL-001, Cardinality & Parallelism): PASSED

==================================================================
  ALL 5 PHOSPHENE DFT TIERS PASSED CLEANLY
==================================================================
```

```text
=== Replaying NDJSON export across all 6 bundled independent kernels ===
Lean paranoid kernel accepts the solution
checked 1210 declarations
lean4lean kernel accepts the solution
nanoda kernel accepts the solution
con-leche: accepted 1209 declarations (--verified)
con-ron: accepted 1209 declarations (--verified)
Lean default kernel accepts the solution
Uses axioms: propext, Quot.sound
=== ALL 6 INDEPENDENT KERNELS ACCEPTED VERIFY.SOLUTION CLEANLY ===
```

---

## In-Tree Living Documentation

In accordance with the **Phosphene Hermetic Documentation Standard**, `realizations` keeps its complete architectural lineage, engineering specifications, and decision records directly in-tree:

* **[`docs/INDEX.md`](docs/INDEX.md):** Master index of living documentation and ADRs.
* **[`docs/SPECIFICATION.md`](docs/SPECIFICATION.md):** Formal system specification, mathematical invariants, and verification roadmap.
* **[`docs/METHODOLOGY.md`](docs/METHODOLOGY.md):** Deep methodological synthesis connecting Jeremy Avigad, Semple & Kneebone, AWS Cedar VGD, and `realizations`.
* **[`docs/demonstrations-and-formalizations.md`](docs/demonstrations-and-formalizations.md):** Five concrete technical demonstrations of syntactic primacy, returnability, and ledger diagnostics.
* **[`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md):** Module topology, import dependency DAG, and layer invariant contracts.
* **[`docs/STANDARDS.md`](docs/STANDARDS.md):** Lean 4 engineering standards, `≤ 100`-line micro-module budget, pure-`Init` core isolation, and DFT rules.
* **[`docs/TESTING_DFT.md`](docs/TESTING_DFT.md):** Canonical 5-tier Phosphene DFT Test Pyramid, test-first cadence, runner topology (`lake test` + dual executables), and Milestone 1–4 roadmap.
* **[`docs/THEORY_PLAN.md`](docs/THEORY_PLAN.md):** Chunked implementation plan for `Theory/`.
* **[`Ledger/SCHEMA.md`](Ledger/SCHEMA.md):** Specification for addressable geometric fact cards and lifecycle transitions.
* **Architectural Decision Records (`docs/records/`):**
  - **[ADR-001](docs/records/ADR-001-bootstrap-and-finite-realizations.md):** Bootstrap & Computable Algebraic Realizations.
  - **[ADR-002](docs/records/ADR-002-geometric-fact-ledger-and-touchstone-promotion.md):** Geometric Fact Ledger & VGD Touchstone Promotion.
  - **[ADR-003](docs/records/ADR-003-synthetic-theory-chunking-and-open-world-invariants.md):** Synthetic Theory Chunking & Open-World Invariants.
  - **[ADR-004](docs/records/ADR-004-deductive-bridge-and-verification-gate.md):** Deductive Bridge & Verification Gate Architecture.
  - **[ADR-005](docs/records/ADR-005-pure-init-core-and-dft-test-pyramid.md):** Pure-Init Core, Phosphene DFT Audits & 5-Tier Test Pyramid.
  - **[ADR-006](docs/records/ADR-006-top-level-spec-and-soundness-bridge.md):** Top-Level Sovereign `Spec/` Library & Certified Soundness Bridge.
  - **[ADR-007](docs/records/ADR-007-synthetic-theorems-fano-independence-and-ledger-promotion.md):** Purely Synthetic Duality & Playfair, Two-Sided Fano Independence & Ledger Promotion.
  - **[ADR-008](docs/records/ADR-008-coordinatization-conics-and-multi-kernel-replay.md):** Coordinatization Configurations, Ideal-Element Conics & 6-Kernel Replay Apex.
  - **[ADR-009](docs/records/ADR-009-constructive-parametric-projective-algebra.md):** Strictly Constructive Parametric Projective Algebra & Hickey–Tellman Naming (`0 Classical.choice`).

---

## Sister Ecosystem Repositories

* **[`phosphene/exact`](https://github.com/phosphene/exact):** Autonomous category theory, homological algebra, and order grounding in pure Lean 4.
* **[`phosphene/quantale`](https://github.com/phosphene/quantale):** Finitary ordered monoids, bounded residuated lattices, and discrete threshold valuation.
* **[`phosphene/phosphene-py-packages`](https://github.com/phosphene/phosphene-py-packages):** Public Python distribution hub for `phosphene-core`, `phosphene-frontmatters`, and `phosphene-mdrag`.

---

## License & Citation

Licensed under the [MIT License](LICENSE).

```bibtex
@software{phosphene_realizations_2026,
  author = {{The Phosphene Project}},
  title = {phosphene/realizations: Lean 4 Core Environment for Verification-Guided Formal Specification, Executable Realization, and Auditable Deductive Verification},
  url = {https://github.com/phosphene/realizations},
  year = {2026}
}
```
