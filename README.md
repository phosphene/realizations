# phosphene/realizations

> *"Although the axiomatic form is the proper one in which to present a mathematical theory, we must not lose sight of the fact that an abstract system can only be fully appreciated when seen in relation to a more concrete background... Nothing, in our opinion, could be more undesirable than that this traditionally elegant subject should be allowed to take on the appearance of being merely a dressing-room in which algebra is decked out in geometrical phraseology."*  
> — **J. G. Semple & G. T. Kneebone**, *Algebraic Projective Geometry* (Oxford University Press, 1952)

> *"In formal deduction, expressions are not mere signs pointing to external ideal entities; they are discrete, algorithmic data structures that can be manipulated, decomposed, verified, and computed upon. The semantics of a formal system is instrumentally subordinate to its syntax."*  
> — **Jeremy Avigad**, *Methodology of Deductive Reasoning*

---

[![Realizations CI](https://github.com/phosphene/realizations/actions/workflows/ci.yml/badge.svg)](https://github.com/phosphene/realizations/actions/workflows/ci.yml)
![Lean 4](https://img.shields.io/badge/Lean_4-v4.36.0-blue.svg)
![Lake](https://img.shields.io/badge/Lake-v5.0.0-blue.svg)
![Dependencies](https://img.shields.io/badge/Dependencies-Batteries_(Zero_Mathlib)-success.svg)
![Axioms](https://img.shields.io/badge/Axioms-Kernel_Audited_(Zero_sorry)-brightgreen.svg)
![Architecture](https://img.shields.io/badge/Architecture-Verification--Guided_Development_(VGD)-orange.svg)

**`phosphene/realizations`** is a sovereign Lean 4 core environment for **verification-guided formal specification, executable mathematical realizations, and multi-kernel deductive verification**.

Operating under the **Open-World Assumption (OWA)**, the platform establishes an epistemic laboratory where coordinate-free synthetic theories (e.g., projective incidence geometry, duality, and affine descent) are decoupled from their algebraic models (e.g., coordinate vector spaces over Galois fields $\mathbb{P}^2(\mathbb{F}_q)$ and affine charts $\mathbb{A}^2(\mathbb{F}_q)$), mediated by an addressable, structured **Geometric Fact Ledger**, and formally bridged through sound proof transfers.

---

## The Core Thesis: Beyond the "Dressing-Room" Fallacy

Modern formal mathematics frequently succumbs to an algebraic reductionist trap: geometric and structural domains are defined immediately as coordinate tuples over rings or fields, discarding the synthetic, incidence-theoretic content of the discipline. As Semple and Kneebone warned in 1952, this reduces geometry to *"a dressing-room in which algebra is decked out in geometrical phraseology."*

`phosphene/realizations` enforces an architectural divorce between:
1. **The Intrinsic Theory:** Coordinate-free synthetic structures defined by primitive sorts, incidence relations, and non-degeneracy axioms.
2. **The Concrete Realization:** Computable, executable algebraic structures whose coordinates serve as Descartes's *structure-reflecting label systems*.
3. **The Empirical Reality Check:** Finite models ($\mathbb{P}^2(\mathbb{F}_2)$, $\mathbb{P}^2(\mathbb{F}_3)$) and ordinary spaces that ground abstract deduction in concrete computation and prevent vacuous reasoning.

---

## Methodological Foundations

The architecture of `realizations` unifies four methodological traditions:

```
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
                      │ Logic-Only Kernel (Zero Mathlib Bloat)    │
                      └───────────────────────────────────────────┘
```

1. **Syntactic Primacy (Jeremy Avigad):** Mathematical expressions are treated as first-class computational data. Proofs, ASTs, and syntactic dualities are manipulated and audited directly.
2. **Returnability & Concrete Grounding (Semple & Kneebone):** Axiomatic theories are not floating abstractions; they must return to and verify against concrete geometrical realizations.
3. **Verification-Guided Development (AWS Cedar VGD):** Specifications are decoupled from complex proofs. Executable, computable operational semantics provide deterministic test oracles before or alongside formal theorem proving.
4. **Hermetic Logic-Only Environment:** Pinned strictly to `Init` and `Batteries` (zero Mathlib dependency), guaranteeing sub-second compilation, total computability, and complete architectural autonomy.

---

## Six-Layer Tri-Partite Architecture

The repository enforces a unidirectional import DAG across six specialized layers:

```
                            ┌────────────────────────┐
                            │    Verify / Audit      │  Layer 6: Axiom Audits & Challenges
                            └───────────┬────────────┘
                                        │
                         ┌──────────────┴──────────────┐
                         ▼                             ▼
              ┌────────────────────┐         ┌────────────────────┐
              │  Proofs / Bridges  │         │    Unit Tests      │  Layer 4 & 5: Soundness
              └──────────┬─────────┘         └─────────┬──────────┘               & Oracles
                         │                             │
                         │      ┌──────────────────────┘
                         ▼      ▼
              ┌────────────────────┐         ┌────────────────────┐
              │    Realizations    │         │       Theory       │  Layer 2 & 1: Models
              │ (Computable F_q)   │         │ (Coordinate-Free)  │               vs. Specs
              └──────────┬─────────┘         └─────────┬──────────┘
                         │                             │
                         └──────────────┬──────────────┘
                                        │
                                        ▼
                            ┌────────────────────────┐
                            │      Fact Ledger       │  Layer 3: Addressable OWA Corpus
                            │    (CommonMark/YAML)   │
                            └────────────────────────┘
```

### Layer Breakdown

| Layer | Directory | Scope & Invariants |
|:---|:---|:---|
| **1. Theory** | `Theory/` | Coordinate-free synthetic incidence structures (`Incidence.lean`), syntactic duality involution (`Duality.lean`), and projective hierarchy / affine descent (`Hierarchy.lean`). Pure definitions; zero algebraic coordinates. |
| **2. Realizations** | `Realizations/` | Computable finite fields ($\mathbb{F}_2, \mathbb{F}_3$ in `FiniteFields.lean`), homogeneous coordinate projective planes ($\mathbb{P}^2(\mathbb{F}_q)$ in `ProjectivePlane.lean`), and affine charts ($\mathbb{A}^2(\mathbb{F}_q)$ in `AffineChart.lean`). 100% computable. |
| **3. Fact Ledger** | `Ledger/` | Addressable, versioned geometric truth cards (`CHAR-001`, `CHAR-002`, `DESCENT-001`). Governed by `Ledger/SCHEMA.md`. |
| **4. Proofs** | `Proofs/` | Deductive bridge proving soundness of concrete models against synthetic axioms (`Soundness.lean`) and synthetic duality theorems (`DualityTheorems.lean`). |
| **5. Unit Tests** | `UnitTests/` | Executable touchstones (`GeometryCases.lean`) verifying finite combinatorial invariants ($|P|=7, |L|=7$ in Fano) with executable pass/fail reporting. |
| **6. Verification** | `Verify/` | Kernel introspection environment (`AxiomAudit.lean`) asserting zero `sorryAx` across all declarations, plus public challenge/solution verification gates (`Challenge.lean`). |

---

## The Geometric Fact Ledger & 4-Stage Lifecycle

In adherence to the Phosphene Open-World Markdown architecture, empirical geometric facts are maintained in `Ledger/facts/*.md`. Every card separates:
* **Outward Envelope (YAML Frontmatter):** Machine-verifiable identity, target models, test bindings, theorem bindings, and literature coordinates.
* **Inward Reality (CommonMark Body):** Human-readable mathematical narrative, historical context, and an in-body **Hot Lookup Table**.

```
    Stage 1: collected ────────► Stage 2: minimized
                                          │
                                          ▼
       Stage 4: proved ◄──────── Stage 3: formalized_test
```

1. **`collected`:** Informal geometric property recorded from literature (e.g. Semple & Kneebone §2.4).
2. **`minimized`:** Isolated to minimal primitive configuration (point/line count, characteristic dependence).
3. **`formalized_test`:** Bound to an executable test case in `UnitTests.GeometryCases` passing in CI.
4. **`proved`:** Bound to a machine-checked theorem in `Proofs.*` with zero unwhitelisted axioms.

Every card is validated in CI by `scripts/verify_ledger.py` to ensure zero broken bindings or frontmatter drift.

---

## Design for Testability (DFT) & Multi-Kernel Verification Gate

To eliminate single-kernel bias and vacuous proofs, `realizations` enforces a strict six-gate verification pipeline:

```text
Gate 1: lake build (Theory, Realizations, Proofs, Verify, UnitTests)
   │
Gate 2: Executable Touchstone Oracle (RealizationsUnitTests)
   │     • Fano Plane (PG(2, 2)): 7 points, 7 lines, 3 points/line, 3 lines/point
   │     • Complete Quadrangle: Diagonal points collinear in Char 2, non-collinear in Char 3
   │     • Affine Descent: Parallel lines intersect at line at infinity L_inf
   │
Gate 3: Deductive Soundness Bridge (Soundness.lean, DualityTheorems.lean)
   │     • Proof transfer from synthetic projective axioms to PG(2, F_q)
   │
Gate 4: Multi-Kernel Axiom Audit (RealizationsVerify / AxiomAudit.lean)
   │     • Introspects Lean Environment: rejects sorryAx and unapproved axioms
   │
Gate 5: Public Challenge Gate (Challenge.lean)
   │     • Decoupled problem-statement vs. solution-token verification
   │
Gate 6: Ledger Frontmatter & AST Audit (verify_ledger.py)
         • Schema conformance, unit test binding validation, theorem binding verification
```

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
lake build

# 3. Run executable unit testing touchstones
lake exe RealizationsUnitTests

# 4. Run multi-kernel axiom audit & verification gate
lake exe RealizationsVerify

# 5. Run fact ledger schema validator
python3 scripts/verify_ledger.py
```

### Expected Test Output

```text
[Touchstone Test Suite: Semple & Kneebone Geometrical Realizations]
  ✔ Fano Plane (PG(2, F2)): 7 points, 7 lines, 3 pts/line, 3 lines/pt
  ✔ Fano Quadrangle: Diagonal points ARE collinear in Char 2
  ✔ F3 Plane (PG(2, F3)): 13 points, 13 lines, 4 pts/line, 4 lines/pt
  ✔ F3 Quadrangle: Diagonal points are NOT collinear in Char 3
  ✔ Affine Descent: Parallel lines intersect at ideal line L_inf
[RealizationsUnitTests: ALL 5 TOUCHSTONES PASSED CLEANLY]

=== Realizations Multi-Kernel Verification Gate ===
[Axiom Audit]
  Inspecting declarations for axiom hygiene...
  ✔ Environment contains NO sorryAx.
  ✔ Axiom footprint strictly approved: [propext, Classical.choice, Quot.sound]
[Challenge Gate]
  Verifying duality challenge-solution pair...
  ✔ Challenge token valid: Solution correctly mirrors syntactic duality.
=== VERIFICATION GATE PASSED (0 FAILURES) ===
```

---

## In-Tree Living Documentation

In accordance with the **Phosphene Hermetic Documentation Standard**, `realizations` contains its complete architectural lineage, engineering specifications, and decision records directly in-tree:

* **[`docs/SPECIFICATION.md`](docs/SPECIFICATION.md):** Formal system specification and mathematical invariants.
* **[`docs/METHODOLOGY.md`](docs/METHODOLOGY.md):** Deep methodological synthesis connecting Jeremy Avigad, Semple & Kneebone, AWS Cedar, and `realizations`.
* **[`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md):** Module topology, dependency DAG, and touchstone invariants.
* **[`docs/STANDARDS.md`](docs/STANDARDS.md):** Coding conventions, micro-module line budgets ($\le 110$ lines), naming rules, and DFT patterns.
* **[`Ledger/SCHEMA.md`](Ledger/SCHEMA.md):** Specification for addressable geometric fact cards and lifecycle transitions.
* **Architectural Decision Records (`docs/records/`):**
  - **[ADR-001](docs/records/ADR-001-bootstrap-and-finite-realizations.md):** Bootstrap & Computable Algebraic Realizations.
  - **[ADR-002](docs/records/ADR-002-geometric-fact-ledger-and-touchstone-promotion.md):** Geometric Fact Ledger & VGD Touchstone Promotion.
  - **[ADR-003](docs/records/ADR-003-synthetic-theory-chunking-and-open-world-invariants.md):** Synthetic Theory Chunking & Open-World Invariants.
  - **[ADR-004](docs/records/ADR-004-deductive-bridge-and-verification-gate.md):** Deductive Bridge & Multi-Kernel Verification Gate.

---

## Sister Ecosystem Repositories

* **[`phosphene/exact`](https://github.com/phosphene/exact):** Autonomous category theory, homological algebra, and order grounding in pure Lean 4.
* **[`phosphene/quantale`](https://github.com/phosphene/quantale):** Finitary ordered monoids, bounded residuated lattices, and discrete threshold valuation.
* **[`phosphene/phosphene-py-packages`](https://github.com/phosphene/phosphene-py-packages):** Public Python distribution hub for `phosphene-core`, `phosphene-frontmatters`, and `phosphene-mdrag`.

---

## License & Citation

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT License](LICENSE-MIT) at your option.

```bibtex
@software{phosphene_realizations_2026,
  author = {{The Phosphene Project}},
  title = {phosphene/realizations: Lean 4 Core Environment for Verification-Guided Formal Specification, Executable Realization, and Multi-Kernel Checks},
  url = {https://github.com/phosphene/realizations},
  year = {2026}
}
```
