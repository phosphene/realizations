---
uri: realizations.docs/index
title: "Realizations Documentation & Architectural Standards"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: living
updated: 2026-12-21
tags:
  - documentation
  - index
  - architecture
  - specification
  - methodology
  - standards
---

# Realizations Documentation & Architectural Standards

This directory establishes hermetic self-sufficiency of documentation, standards, and operational guidelines for `phosphene/realizations`. Any researcher, autonomous agent, or automated verification harness operating inside this repository does not require external repository access or ephemeral chat transcripts to understand its complete mathematical lineage, architectural invariants, design decisions, and verification gates.

---

## 1. Document Projections (Phosphene Architecture)

- **[Specification & Verification Environment](SPECIFICATION.md):**  
  Canonical ground specification: thesis, directory decomposition (`Theory/`, `Realizations/`, `UnitTests/`, `Ledger/`, `Proofs/`, `Verify/`), 5-tier DFT verification pyramid summary, and test-first roadmap.
- **[Design for Testability (DFT) & 5-Tier Test Pyramid](TESTING_DFT.md):**  
  Full specification of the 5-tier Lean 4 test pyramid (Static/Lint/Snapshots → Unit Oracles → `Plausible` Properties & Active Falsification → Ledger Touchstones → Kernel Proofs & Multi-Kernel Apex), test-first loop, runner topology (`lake test` + dual executables), and Milestone 1–4 execution plan.
- **[Methodological Foundation: Avigad, Semple & Kneebone, and AWS Cedar](METHODOLOGY.md):**  
  The four-pillar epistemics: Jeremy Avigad's syntactic primacy, Semple & Kneebone's geometric realizations and Descartes's structure-reflecting label systems, ordinary space and concrete mathematics as operational reality checks, and AWS Cedar's Verification-Guided Development (VGD) adapted via two seams to axiomatic mathematics.
- **[Formal Demonstrations: Syntactic Primacy, Semantic Illumination, and Returnable Grounding](demonstrations-and-formalizations.md):**  
  Five concrete technical demonstrations of syntactic independence (`CHAR-001`), operational returnability ($\mathrm{Ret}$), Descartes's algorithmic labels, algebraic elimination of limits ($z = 0$), and the four ledger diagnostic categories.
- **[System Architecture & Invariant Contracts](ARCHITECTURE.md):**  
  Five-layer (seven-component) module topology, three-way Layer 1 disjointness (`Theory` ⊥ `Spec` ⊥ `Realizations`), unidirectional import DAG, Option B `Verify/Challenge.lean` scope, pure-`Init` core isolation, and returnability touchstone loops.
- **[Lean 4 Engineering & DFT Standards](STANDARDS.md):**  
  Pure `Init` core (zero external deps in `Theory/`, `Spec/`, `Realizations/`, `Proofs/`), `Batteries`/`Plausible` isolation in `UnitTests/` & `Verify/`, strictly constructive `[propext, Quot.sound]` axiom budget (`0 Classical.choice`), the **2D Modularity Law** (`≤ 100` lines/file × DAG depth ceilings × zero internal barrel imports), derived typeclasses (`DecidableEq`, `Repr`, `Inhabited`), and computational reflection bridges.
- **[Lean 4 Proof Architecture Standard (`Proofs.*`)](PROOF_ARCHITECTURE.md):**  
  Internal three-layer proof stratification inside `Proofs/` (Sub-Layer P1 representation & terminating `@[simp]` normal forms → Sub-Layer P2 computable `canonicalPoint`/`canonicalLine`/`joinLine`/`meetPoint` constructors & explicit `Incident` API → Sub-Layer P3 plumbing-free domain theorems), reconciled with `0 Classical.choice`, `simpNF`/`simpComm` linting, 2D Modularity DAG budgets, and the Two-Pass Engineering Protocol.
- **[Synthetic Theory Implementation Plan](THEORY_PLAN.md):**  
  Chunked implementation roadmap for `Theory/Incidence.lean` (minimal synthetic interface), `Theory/Duality.lean` (syntactic duality), and `Theory/Hierarchy.lean` (hierarchy descent skeleton).
- **[Rational Plane Design (`ℙ²(ℚ)`): Formalisms, Genealogies & Design Thinking](RATIONAL_PLANE_DESIGN.md):**  
  Phosphene literate design document for breaking the finite-field barrier into infinite characteristic-zero $\mathbb{P}^2(\mathbb{Q})$: Wedderburn/Moulton/Avigad/Semple–Kneebone genealogy, `ComputableField` vs. `FiniteComputableField` split, plain-data `Rational` + extrinsic `ReducedRational`, two-lemma cross-multiplication proof architecture, `Collineation` contract transfer, and bounded-rational DRT strategy.
- **[Rational Moulton Plane Design (`ℳ(ℚ)`): Formalisms, Genealogies & Design Thinking](MOULTON_PLANE_DESIGN.md):**  
  Phosphene literate design document for complete two-sided syntactic independence of `DesarguesAxiom` via the Rational Moulton Plane $\mathcal{M}(\mathbb{Q})$: Hilbert–Moulton genealogy, monotone warps $\psi(x)$ & $\chi(m)$, plain-data zero-quotient projective completion, 7-point integer translation-breakdown witness ($q = (-4, 4) \notin H_\infty$), constructive `ReducedRational` order, `COORD-002` Ledger promotion, and Contract 18.
- **[Linear-Algebraic Primitives Design (`LinearTransform3`, `InvertibleTransform3`, `ReferenceFrame3` & `PolarityForm3`)](LINEAR_ALGEBRA_PRIMITIVES_DESIGN.md):**  
  Phosphene literate design document for Path 1 of the Dual-Path Semple–Kneebone architecture under Frege–Tellman naming discipline: plain-data `LinearTransform3` & `BilinearForm3` (`Realizations/`), duality adjointness & exterior-proved adjugate/determinant laws, `InvertibleTransform3` collineations ($\mathrm{PGL}_3(F)$), sharp 4-point `ReferenceFrame3` transitivity, general `PolarityForm3` von Staudt ovals, plus ticketed Path 2 (Synthetic Geometry Spine).

---

## 2. Architectural Decision Records (`docs/records/`)

- **[ADR-001: Bootstrap & Computable Algebraic Realizations](records/ADR-001-bootstrap-and-finite-realizations.md):**  
  Bootstrapping Lean 4.36.0 with zero Mathlib footprint; unindexed homogeneous records (`Point3`, `Line3`) and total cross-products eliminating geometric case-splits.
- **[ADR-002: Geometric Fact Ledger & VGD Touchstone Promotion](records/ADR-002-geometric-fact-ledger-and-touchstone-promotion.md):**  
  Designing `Ledger/SCHEMA.md` with Inward CommonMark / Outward InvariantStatic boundaries, automated validation via `phosphene-frontmatters` and `phosphene-mdrag`, and promoting `CHAR-001` and `DESCENT-001` to `formalized_test`.
- **[ADR-003: Synthetic Theory Chunking & Open-World Invariants](records/ADR-003-synthetic-theory-chunking-and-open-world-invariants.md):**  
  Chunked execution plan for `Theory/`; enforcing that `ProjectivePlane` does not assert Fano's axiom or Desargues's axiom so that $\mathbb{P}^2(\mathbb{F}_2)$ remains an admissible model.
- **[ADR-004: Deductive Bridge and Multi-Kernel Verification Gate](records/ADR-004-deductive-bridge-and-verification-gate.md):**  
  Formalizing `Proofs/Duality.lean`, in-tree environment axiom auditing via metaprogramming (`Verify/AxiomAudit.lean`), and public contract verification (`lake exe RealizationsVerify`).
- **[ADR-005: Pure-Init Core, Phosphene DFT Audits & 5-Tier Test Pyramid](records/ADR-005-pure-init-core-and-dft-test-pyramid.md):**  
  Enforcing pure-`Init` core isolation, `≤ 100`-line micro-modules, `Hygiene`/`ModuleGraph`/`AxiomAudit` kernel gates, Option B `Verify/Challenge.lean`, two-seam Cedar VGD, and the 5-tier test-first pyramid roadmap.
- **[ADR-006: Top-Level Sovereign `Spec/` Library & Certified Soundness Bridge](records/ADR-006-top-level-spec-and-soundness-bridge.md):**  
  Elevating `Spec/` to top-level status (AWS Cedar `Cedar/Spec/` sovereignty), three-way Layer 1 disjointness (`Theory` ⊥ `Spec` ⊥ `Realizations`), proof-free `Realizations/Canonical.lean`, `Spec → Theory` reflection soundness, and certified `F2`/`F3` `ProjectivePlane` instances + `CounterModels.lean`.
- **[ADR-007: Purely Synthetic Duality & Playfair, Two-Sided Fano Independence & Ledger Promotion](records/ADR-007-synthetic-theorems-fano-independence-and-ledger-promotion.md):**  
  Constructive coordinate-free duality & Playfair's axiom, open-world `Theory/Configurations.lean`, universal `FanoAxiom` on $\mathbb{P}^2(\mathbb{F}_3)$ via projective Cramer & `det3`, orphan-module barrel auditing, and promoting `CHAR-001`/`CHAR-002`/`DESCENT-001` to `proved`.
- **[ADR-008: Coordinatization Configurations, Ideal-Element Conics & 6-Kernel Replay Apex](records/ADR-008-coordinatization-conics-and-multi-kernel-replay.md):**  
  Open-world `Theory/{Desargues,Pappus}.lean`, `Spec/Configurations.lean`, `Realizations/Conic.lean` circular points at infinity in $\mathbb{P}^2(\mathbb{F}_5)$, `COORD-001`/`IDEAL-001` promoted to `proved`, `Verify/Comparator.lean`, and 6-kernel independent replay (`leanexport` + `lake check --paranoid`).
- **[ADR-009: Strictly Constructive Parametric Projective Algebra & Hickey–Tellman Naming](records/ADR-009-constructive-parametric-projective-algebra.md):**  
  `PointCoordinates`/`HomogeneousPoint` naming alignment, constructive `LawfulField` & Grassmann exterior algebra, parametric `ProjectivePlane`, `Fano ↔ char ≠ 2`, universal `Desargues` & `Pappus` over every `LawfulField`, 14 frozen contracts, and strictly `0 Classical.choice` across all 6 kernels.
- **[ADR-010: Bundled `IncidenceStructure`, Extrinsic `IsProjectivePlane`, Lean 4 `module` System & Legibility Laws](records/ADR-010-bundled-incidence-structure-and-lean-module-system.md):**  
  Replacing unbundled geometric typeclasses with plain-data `IncidenceStructure` + extrinsic `IsProjectivePlane I : Prop`, adopting Lean 4's `module` system (`public import` vs. private `import`, `Proofs` public DAG depth `10 → 5`) verified by negative `sorry`-injection mutation testing, cohesive `≤ 160`-line sizing, Two-Plane framing, and the Four Legibility Laws.
- **[ADR-011: Synthetic Collineations, Polarities & Von Staudt Conics](records/ADR-011-synthetic-polarity-and-von-staudt-conics.md):**  
  Coordinate-free `Collineation`, `Correlation`, `Polarity`, and von Staudt conics in `Theory/Polarity.lean`, purely synthetic tangent uniqueness (`Proofs/Polarity.lean`), parametric `unitPolarity F` bridging `IDEAL-001` (`unitConicBool`), and two-sided characteristic bifurcation of `IsOvalConic` (`char = 2` vs `char ≠ 2`).
- **[ADR-012: ComputableField Split, Plain-Data Rational & Infinite Projective Plane `ℙ²(ℚ)`](records/ADR-012-computable-field-split-and-rational-plane.md):**  
  Separating `ComputableField` from `FiniteComputableField`, plain-data `Realizations/Rational.lean` + constructive extrinsic `ReducedRational` (`0 Classical.choice`), synthetic `CollineationTransfer`, harvesting all 5 universal theorems on infinite $\mathbb{P}^2(\mathbb{Q})$, bounded-rational `Plausible` DRT, and Contract 15 (`RationalPlaneUniversalContract`) across all 6 kernels.
- **[ADR-013: Rational Moulton Plane `ℳ(ℚ)` & Complete Two-Sided Syntactic Independence of Desargues's Axiom](records/ADR-013-rational-moulton-plane-and-desargues-independence.md):**  
  Plain-data zero-quotient `Realizations/Moulton.lean`, constructive `ReducedRational` order (`Proofs/Algebra/RationalOrder.lean`), two-warp `IsProjectivePlane` proof & 7-point affine-translate Desargues refutation (`Proofs/Moulton/`), `COORD-002` Ledger promotion, bounded-rational `Plausible` DRT, and Contract 16 (`DesarguesIndependenceContract`, 18 total contracts across all 6 kernels).
