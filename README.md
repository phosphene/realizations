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

**`phosphene/realizations`** is a standalone Lean 4 core environment for **verification-guided formal specification, executable geometric realizations, strictly constructive deductive proofs, and independent multi-kernel replay**.

Operating under the **Open-World Assumption (OWA)**, it separates coordinate-free synthetic theories (`Theory/`), a thin sovereign executable reference specification (`Spec/`), and computable algebraic realizations (`Realizations/` — Descartes's *structure-reflecting label systems* over finite fields $\mathbb{F}_2$, $\mathbb{F}_3$, $\mathbb{F}_5$), mediates them through an addressable **Geometric Fact Ledger** (`Ledger/`), and certifies their correspondence via strictly constructive proofs (`Proofs/`, **`0 Classical.choice`**) independently replayed across six proof checkers (`Verify/`).

---

## Core Thesis & Methodological Synthesis

Formalizations routinely collapse projective geometry into coordinate algebra from line one—reducing a synthetic incidence theory to what Semple and Kneebone called *"a dressing-room in which algebra is decked out in geometrical phraseology."* `phosphene/realizations` prevents that collapse by synthesizing four disciplined traditions (elaborated in full in [`docs/METHODOLOGY.md`](docs/METHODOLOGY.md)):

1. **Syntactic Primacy (Jeremy Avigad):** Formal languages, axioms, and derivations are primary finite objects; semantic models illuminate syntax by witnessing consistency, two-sided syntactic independence (e.g., $\mathbb{P}^2(\mathbb{F}_2) \not\models \mathrm{Fano}$ vs. $\mathbb{P}^2(\mathbb{F}_3) \models \mathrm{Fano}$), and definitional sharpness.
2. **Returnable Realizations (Semple & Kneebone):** Abstract axiomatic theories continuously return to concrete realizations (`PointCoordinates` / `HomogeneousPoint` and `LineCoordinates` / `HomogeneousLine`) so geometric claims are exercised, falsified, and appreciated against finite models.
3. **Verification-Guided Development (AWS Cedar VGD):** A thin, proof-free executable `Spec/` stands sovereign between `Theory/` and `Realizations/`—enabling randomized differential testing (`Realizations == Spec` via `Plausible`) before and alongside constructive soundness proofs (`Proofs/`).
4. **Minimal TCB, Strict Constructivity & Lean 4 `module` Modularity:** Zero Mathlib dependency. The core compiles against pure Lean 4 `Init`, depends strictly on `[propext, Quot.sound]` (**zero `Classical.choice`**, zero `sorryAx`, zero `noncomputable` in `Spec/` and `Realizations/`), models geometries as explicit bundled `structure` values (`IncidenceStructure` + extrinsic `IsProjectivePlane`), and enforces Lean 4 `module` public/private separation alongside the **2D Modularity Law** and **Four Legibility Laws** ([`docs/STANDARDS.md`](docs/STANDARDS.md)).

---

## Two Planes: Thinking Core vs. Trust Harness

Conceptually, the repository splits into two cleanly separated planes—keeping mathematical content foregrounded while automated assurance stays out of the way (full invariant matrix in [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md)):

```text
  TRUST HARNESS (Assurance, Differential Oracles & Multi-Kernel Replay)
    [ Verify/ ] ──────────────► Theory/, Spec/, Realizations/, Proofs/, Lean, Batteries
    [ UnitTests/ ] ───────────► Spec/, Realizations/, Plausible, Batteries

  THINKING CORE (Pure Lean 4 Init, `module`-Isolated, 0 Classical.choice)
    [ Proofs/ ] ──────────────► Theory/, Spec/, Realizations/   (private proof imports)
    [ Theory/ ]   ∥   [ Spec/ ]   ∥   [ Realizations/ ]         (three-way disjoint)
    [ Ledger/ ]               (CommonMark/YAML empirical fact cards)
```

| Plane | Directory | Role |
|:---|:---|:---|
| **Thinking Core** | `Theory/` | Coordinate-free synthetic `IncidenceStructure`, extrinsic `IsProjectivePlane`, syntactic duality (`I.dual`), affine descent, and open-world Fano/Desargues/Pappus axioms. |
| **Thinking Core** | `Spec/` | Thin sovereign executable reference semantics (AWS Cedar `Cedar/Spec/` counterpart): coordinate-free incidence, configurations, and conic classification (`0 noncomputable`). |
| **Thinking Core** | `Realizations/` | Computable coordinate frame models (`PointCoordinates`, `LineCoordinates`, pure-enum $\mathbb{F}_2/\mathbb{F}_3/\mathbb{F}_5$, canonical normalization, affine charts, conics; `0 noncomputable`). |
| **Thinking Core** | `Proofs/` | Strictly constructive (`0 Classical.choice`) deductive bridge: `LawfulField`, Grassmann exterior algebra, parametric `IsProjectivePlane`, `Fano ↔ char ≠ 2`, universal `Desargues` & `Pappus`, purely synthetic duality & Playfair, `Spec → Theory` soundness, and `CounterModels`. |
| **Thinking Core** | `Ledger/` | Addressable, versioned geometric fact cards (`collected → minimized → formalized_test → proved`), schema-audited against Lean declarations ([`Ledger/SCHEMA.md`](Ledger/SCHEMA.md)). |
| **Trust Harness** | `UnitTests/` | Compile-time snapshots, unit oracles, `Plausible` differential cross-checks (`Realizations == Spec`), active counterexample falsification, and Ledger touchstones. |
| **Trust Harness** | `Verify/` | Frozen `Challenge`/`Solution` contract boundary (`Proofs` privately imported), `Hygiene`, `ModuleGraph` (public & total DAG depth), `Lint`, `AxiomAudit`, `Comparator`, and 6-kernel independent replay (`Lean default`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`). |

---

## Quickstart

**Prerequisites:** [Elan](https://github.com/leanprover/elan) (Lean 4) and Python 3.10+ (for ledger validation).

```bash
# Build all libraries, test suites, and verification binaries
lake build Theory Spec Realizations Proofs Verify UnitTests RealizationsUnitTests RealizationsVerify RealizationsMultiKernel RealizationsTestSuite

# Run the unified 5-tier Phosphene DFT pyramid (Tiers 1–5 + kernel Ledger bindings)
lake test

# Replay the transitive closure of Verify.Solution across 6 independent kernels (native Lean)
lake exe RealizationsMultiKernel              # Linux / CI (bwrap sandboxed)
lake exe RealizationsMultiKernel --no-sandbox # macOS local

# Validate Geometric Fact Ledger Markdown & YAML frontmatter schema
python3 scripts/verify_ledger.py
```

Standalone executables are also available (`lake exe RealizationsUnitTests` for Tiers 2–4; `lake exe RealizationsVerify` for Tiers 1 & 5). Exact contract inventories and declaration counts live in [`Verify/Challenge.lean`](Verify/Challenge.lean) and live `lake test` output.

---

## Documentation Hierarchy

In accordance with the **Phosphene Hermetic Documentation Standard**, the complete architectural lineage, engineering specifications, and decision records live directly in-tree:

| Document | Scope |
|:---|:---|
| [`docs/INDEX.md`](docs/INDEX.md) | Master documentation index and full registry of Architectural Decision Records (`ADR-001`–`ADR-010`). |
| [`docs/METHODOLOGY.md`](docs/METHODOLOGY.md) | Deep synthesis of Avigad's syntactic primacy, Semple & Kneebone's returnable realizations, Curry–Howard parametricity, and AWS Cedar VGD. |
| [`docs/demonstrations-and-formalizations.md`](docs/demonstrations-and-formalizations.md) | Five concrete technical demonstrations of syntactic independence, returnability, and algebraic limit elimination. |
| [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) | Layered topology, import DAG invariants, and the returnability touchstone cycle. |
| [`docs/STANDARDS.md`](docs/STANDARDS.md) | Lean 4 engineering standards, pure-`Init` isolation, constructive axiom budget, **2D Modularity Law**, and **Four Legibility Laws**. |
| [`docs/TESTING_DFT.md`](docs/TESTING_DFT.md) | 5-tier Phosphene DFT Test Pyramid, active CI gates, runner topology, and milestone history. |
| [`docs/SPECIFICATION.md`](docs/SPECIFICATION.md) | Formal system specification, mathematical invariants, and verification roadmap. |
| [`Ledger/SCHEMA.md`](Ledger/SCHEMA.md) | Addressable geometric fact card schema, frontmatter contract, and 4-stage lifecycle. |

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
