# `realizations` — Specification & Verification Environment

> **Tagline:** *Lean 4 core environment for verification-guided formal specification, executable realization, and independent multi-kernel checks.*

> "Although the axiomatic form is the proper one in which to present a mathematical theory, we must not lose sight of the fact that an abstract system can only be fully appreciated when seen in relation to a more concrete background; and this is the reason why we have prefaced the formal development of projective geometry with two introductory chapters of a more informal character."
> — J. G. Semple & G. T. Kneebone, *Algebraic Projective Geometry*, Chapter I

---

## 1. Overview & Thesis

`realizations` is an open-source Lean 4 core environment for **algebraic projective geometry** in which **synthetic incidence theory** and **concrete algebraic realizations** are held as two distinct realities joined across an explicit, auditable boundary.

Inspired by **Verification-Guided Development (VGD)** (as pioneered in AWS Cedar) and structured around the classical **Projective Hierarchy** (projective, affine, and Euclidean geometry), the repository refuses either to reduce geometry to algebraic phraseology or to sever formal deduction from concrete realizations:

1. **Synthetic Theory (`Theory/`):** Define abstract points, lines, incidence relations, duality, transformation-group invariants, and configuration axioms (such as Desargues's and Pappus's theorems) cleanly in Lean 4 core—giving precedence to geometrical content free of coordinates, base fields, parallelism, or metric assumptions.

2. **Executable Algebraic Realizations (`Realizations/`):** Construct concrete, computable coordinate models in `Type`—beginning with homogeneous projective planes $\mathbb{P}^2(\mathbb{F}_q)$ over finite fields, then descending through the Projective Hierarchy to affine charts $\mathbb{A}^2$ (by distinguishing the line at infinity $z = 0$) and Euclidean realizations.

3. **Fact Ledger & Verification (`Ledger/` & `Verify/`):** Collect concrete geometric facts, characteristic-specific properties, ideal-element distinctions, and coordinatization witnesses, validate executable models via Lean unit tests, and seal formal proofs through independent multi-kernel replay.

---

## 2. Literate Genealogy: From Empirical Facts to Formal Realizations

The structure of this repository—splitting `Theory/`, `Realizations/`, `Ledger/`, and `Verify/`—did not emerge as an arbitrary software pattern. It descends directly from the historical and methodological genealogy of algebraic projective geometry articulated by J. G. Semple and G. T. Kneebone in the Preface and Chapters I–II of *Algebraic Projective Geometry*. Every structural boundary in `realizations` answers directly to a specific principle in that lineage.

### 2.1 The Two Revolutions and the Necessity of a Concrete Background

Kneebone traces modern mathematics through two historical transitions that still govern how a formal specification must be built:

> We see, then, that in the period which elapsed between the first beginnings of mathematics and the conscious adoption of the modern axiomatic method, two major revolutions took place in mathematical thinking. First, the mere collecting of useful or interesting facts gave place to the rational deduction of theorems; and then, much later, mathematicians began to detach themselves from experience and to concentrate on the study of formal axiomatic systems. Neither of the revolutions came about suddenly, and the second is in a sense still in progress.

Because the second revolution is still in progress—and because formal axiomatic systems detached completely from concrete touchstones easily become vacuous or mis-specified—our environment refuses to discard the earlier stages. Instead, it preserves all three stages simultaneously: `Ledger/` preserves the disciplined collecting of concrete geometric facts; `Proofs/` enacts the rational deduction of theorems; and `Theory/` isolates the formal axiomatic system.

This deliberate coexistence directly operationalizes Kneebone's opening principle above: `Theory/` supplies the axiomatic form proper to presenting a mathematical theory, while `Realizations/` and `UnitTests/` supply the concrete background against which that abstract system can be fully appreciated, exercised, and checked before formal proof effort is committed.

### 2.2 Abstract Structures and Their Realizations

The repository takes its name from Kneebone's exact account of how abstract structures stand in relation to their concrete realizations—a relation broader than mathematics alone, since a realization may be found in physical experience (such as ordinary space) just as well as inside a more concrete mathematical system:

> Mathematics, then, is concerned with abstract systems of various kinds, each defined by a suitable set of axioms, which serves to characterize its structure. But although, from the point of view of pure mathematics, each structure is regarded as self-contained, the mathematical scheme usually has one or more concrete 'realizations', that is to say, the structure is usually to be found (possibly only to a certain degree of approximation) in a more concrete system. Abstract euclidean geometry of three dimensions, for instance, has as one of its realizations the structure of ordinary space. Indeed this is what led to its discovery, as well as what makes it so much more interesting than other systems which are logically of equal status with it. We do not, of course, always have to go all the way back to everyday experience for a realization of a mathematical formalism, since one is usually provided, as in the arithmetical example already considered, by a more concrete part of mathematics itself.

Keeping the concept of a *realization* at this higher level of generality—encompassing ordinary space alongside internal mathematical constructions—establishes the exact division of labor in our Lean 4 workspace. `Theory/` defines self-contained abstract systems characterized solely by their axioms. Within the broader horizon of possible realizations, `Realizations/` supplies those concrete realizations that can be represented and executed inside a more concrete part of mathematics itself: computable finite fields, linear algebra, and homogeneous coordinate arithmetic written in `Type`.

### 2.3 The Projective Hierarchy, Linear Symmetry, and Concrete Specializations

Following Klein's Erlangen Programme, Kneebone organizes classical geometry into three nested layers—projective, affine, and Euclidean—characterized by their underlying transformation groups and invariants. Projective geometry sits at the apex because its symmetry and linear algebraic representation simplify the entire hierarchy:

> Projective geometry is more symmetrical than euclidean, by virtue both of the existence of a principle of duality and also of the fact that it may be handled by means of homogeneous coordinates. When homogeneous coordinates are used for this purpose, the algebra has the merit of being either already linear or else readily made so. Thus the system of projective geometry is easy to work out and equally easy to comprehend when it has been worked out.

From that symmetrical apex, the lower geometries are recovered systematically by distinguishing specific ideal elements rather than inventing disconnected frameworks:

> Finally, the essentials of euclidean geometry may be treated projectively by the simple artifice of introducing the line at infinity and the circular points. We thus have two geometries, projective geometry and euclidean geometry, which fit naturally together and which between them include most of the classical geometrical theorems. It is convenient to take in conjunction with them affine geometry, an intermediate geometry that is more general than euclidean but less so than projective; and the projective hierarchy is then complete.

In the Preface, Semple and Kneebone make explicit why exhibiting these concrete specializations is indispensable to formal work:

> Throughout the book, moreover, we have laid considerable emphasis on euclidean and affine specializations of projective results. This hardly needs justification. It is the experience of both the authors, and of most of those whom they have taught, that the exhibition of concrete instances of the rather formal projective concepts and results always endows these with a new prestige and stimulates interest in them as nothing else could at this stage.

Accordingly, `Theory/` and `Realizations/` are organized along this three-tier **Projective Hierarchy**:
* **Projective layer:** Invariants of conical projection (incidence, collinearity, tangency, cross-ratio, duality, conics).
* **Affine layer:** Invariants of parallel projection (parallelism, position ratio $AP / PB$, splitting conics into ellipses, hyperbolas, and parabolas), obtained by fixing a line at infinity $H_\infty$.
* **Euclidean layer:** Invariants of rigid displacements (length, angle, circles), recovered projectively via the line at infinity and the circular points.

### 2.4 Precedence of Geometrical Content Over Algebraic Phraseology

In the Preface, Semple and Kneebone issue a decisive methodological warning about algebraic treatments of geometry—a warning that directly governs the boundary between `Theory/` and `Realizations/`:

> In spite, however, of treating geometry algebraically, we have tried never to lose sight of the synthetic approach perfected by such geometers as von Staudt, Steiner, and Reye. If one consideration has been more prominent in our minds than any other it is that of giving precedence to the geometrical content of the system and the geometrical way of thinking about it. Nothing, in our opinion, could be more undesirable than that this traditionally elegant subject should be allowed to take on the appearance of being merely a dressing-room in which algebra is decked out in geometrical phraseology. We have, therefore, tried to show that although the basis of the formal structure is algebraic, the structure itself is thoroughgoing geometry, inasmuch as its concepts, its methods, and its results are all essentially dependent on geometrical ideas.

Chapter I sharpens this distinction between synthetic reasoning and analytical computation:

> In a synthetic treatment we argue directly about geometrical entities (points, lines, etc.) and geometrical relations between them, whereas in an analytical treatment we first represent the geometrical entities by coordinates or equations, in order to be able to use the technique of algebraic manipulation.

Why coordinates succeed as a realization—without reducing geometry to mere algebraic manipulation—is explained by Kneebone's characterization of Descartes's innovation:

> Descartes's new technique of coordinates, on the other hand, made use of a system of labels which itself possesses a mathematical structure capable of reflecting the structure of the system labelled.

This triad of principles dictates the exact separation between `Theory/` and `Realizations/`. `Theory/` safeguards the synthetic tradition of von Staudt, Steiner, and Reye so that the repository's concepts, methods, and theorems remain thoroughgoing geometry rather than algebra dressed in geometrical phraseology. `Realizations/` then constructs Descartes's structure-reflecting label systems—homogeneous triads $(x, y, z)$ and linear equations $ax + by + cz = 0$—whose computable algebraic basis reflects and executes the geometrical structure without usurping it.

### 2.5 Ideal Elements and the Algebraic Resolution of Case-Splits

In Euclidean geometry, lines split awkwardly into intersecting pairs and parallel pairs. Kneebone shows how adjoining ideal elements eliminates that case-split completely:

> If we agree to replace the phrase 'absolute direction' by 'point at infinity', and if we class together all the points at infinity as a single line at infinity, the three properties can be replaced by one, namely: There is a unique line through any two distinct points, and any two distinct lines have a unique point in common. In this way it is possible to construct a rigorous and serviceable theory of points at infinity.

Once homogeneous coordinates $(x, y, z) \neq (0, 0, 0)$ are introduced—where ordinary points satisfy $z \neq 0$ (connected to affine coordinates by $X = x / z$ and $Y = y / z$) and ideal points lie on the unique line at infinity $z = 0$—limits disappear completely into linear algebra:

> Although it was the consideration of a limiting process that originally led us to the notion of points at infinity, we now see that such points can be treated purely algebraically. When once we have introduced the representation of the plane by homogeneous cartesian coordinates x, y, z, we can dispense with limits in this context, and parallelism is made to depend on a distinction between ordinary and ideal elements in our extended geometrical system.

This directly motivates both our homogeneous realization in `Realizations/ProjectivePlane.lean` and our fact ledger in `Ledger/`: homogeneous coordinates make the projective layer uniform and total, while descending to an affine chart ($z \neq 0$) or specializing to a finite-characteristic field ($\mathbb{F}_2$) brings forward concrete structural facts—parallelism, the distinguished line $z = 0$, and characteristic-specific incidence properties—that `Ledger/` collects as explicit witnesses.

---

## 3. Core Design Principles

* **Pure `Init` Core & Isolated Test/Audit Dependencies (Minimal TCB):** Core mathematical libraries (`Theory/`, `Realizations/`, `Proofs/`) depend strictly on Lean 4 core (`Init`) with zero external dependencies (zero Mathlib, zero Batteries). Lightweight testing and linting dependencies (`Batteries`, and planned `Plausible`) are isolated strictly to `UnitTests/` and `Verify/`. This keeps build times fast, native compilation practical, and the Trusted Computing Base (TCB) minimal and auditable.

* **Precedence of Geometrical Content:** Synthetic incidence axioms in `Theory/` remain pure, coordinate-free, and genuinely geometric—preventing the formalization from collapsing into algebra dressed in geometrical phraseology.

* **Executable Realizations First (Adapted Cedar VGD):** Concrete algebraic models—beginning with finite projective planes such as the Fano plane $\mathbb{P}^2(\mathbb{F}_2)$ and $\mathbb{P}^2(\mathbb{F}_3)$—are written as total, computable Lean 4 definitions in `Type`. Because `Theory/` is axiomatic (`Prop`) rather than an executable evaluator, Cedar's VGD paradigm is adapted across two seams: (1) executable touchstone oracles cross-checking fast algebraic coordinate operations against exhaustive relational incidence semantics (`UnitTests/`), and (2) deductive soundness bridges proving concrete models satisfy synthetic axioms (`Proofs/`).

* **Auditable Verification & Zero Single-Kernel Trust (Target):** Passing Lean's elaborator and default C++ kernel is necessary but not sufficient. Today, `Verify/` enforces in-tree environment axiom auditing (`propext`, `Quot.sound`, `Classical.choice` only; zero `sorryAx`) and frozen `Challenge`/`Solution` contracts. In Phase 3, compiled proof graphs will additionally clear sandboxed contract comparison (`lake comparator`) and independent replay across multiple external checkers (`lean4export`, `nanoda`, `lean4lean`).

---

## 4. Repository Layout (`[Implemented]` vs. `[Planned]`)

```text
realizations/
├── lean-toolchain              # [Implemented] Pinned Lean 4 toolchain (v4.36.0)
├── lakefile.toml               # [Implemented] Lake configuration (core + Batteries for Tests/Verify)
├── Theory/                     # Synthetic projective theory & hierarchy (Pure Init)
│   ├── Incidence.lean          # [Implemented] Abstract points, lines, incidence & ProjectivePlane
│   ├── Duality.lean            # [Implemented] Syntactic duality signature & dual incidence
│   ├── Hierarchy.lean          # [Implemented] ProjectiveLayer & AffineDescent via idealLine
│   └── Configurations.lean     # [Planned]     Desargues, Pappus, Fano & quadrangle axioms
├── Realizations/               # Executable algebraic coordinate models (Pure Init, 100% Computable)
│   ├── FiniteFields/           # [Implemented] Bundled ComputableField class, F2, F3 (<= 100 lines each)
│   ├── FiniteFields.lean       # [Implemented] Barrel re-export for finite fields
│   ├── ProjectivePlane.lean    # [Implemented] Homogeneous triads [x : y : z] over F_q
│   ├── AffineChart.lean        # [Implemented] Affine realizations A^2 via line at infinity z = 0
│   └── EuclideanChart.lean     # [Planned]     Euclidean invariants via circular points / metric
├── UnitTests/                  # Internal executable spec & model touchstones
│   ├── Main.lean               # [Implemented] Entrypoint for `lake exe RealizationsUnitTests`
│   └── GeometryCases.lean      # [Implemented] Finite incidence, quadrangle & affine descent suites
├── Proofs/                     # Machine-checked formal theorems (Pure Init)
│   ├── F2Realization.lean      # [Implemented] Fano incidence bridge & reflection checks
│   ├── Duality.lean            # [Implemented] Concrete dual frame witness (general synthetic planned)
│   └── Coordinatization.lean   # [Planned]     Full canonical ProjectivePlane instances & char theorems
├── Ledger/                     # Structured collection of concrete geometric facts
│   ├── SCHEMA.md               # [Implemented] Inward CommonMark / Outward YAML frontmatter schema
│   └── facts/                  # [Implemented] Addressable fact cards (CHAR-001, CHAR-002, DESCENT-001)
├── scripts/
│   └── verify_ledger.py        # [Implemented] Automated ledger schema, AST & Lean binding validator
└── Verify/                     # Frozen contracts, Phosphene DFT audits & multi-kernel harnesses
    ├── Hygiene.lean            # [Implemented] UTF-8, control-char & <= 100-line micro-module audit
    ├── ModuleGraph.lean        # [Implemented] Kernel import DAG & pure-Init core purity audit
    ├── AxiomAudit.lean         # [Implemented] Kernel axiom whitelist & hard Realizations computability audit
    ├── Challenge.lean          # [Implemented] Frozen public contract (Theory + Realizations)
    ├── Solution.lean           # [Implemented] Proof entrypoint discharging Challenge contracts
    ├── Main.lean               # [Implemented] Entrypoint for `lake exe RealizationsVerify`
    └── ci_check.sh             # [Planned]     Sandboxed `lake comparator` + multi-kernel replay gate
```

---

## 5. The 5-Tier Phosphene DFT Test Pyramid

Verification in `realizations` follows a **5-tier test-first DFT pyramid** (detailed in [`docs/TESTING_DFT.md`](TESTING_DFT.md) and [`ADR-005`](records/ADR-005-pure-init-core-and-dft-test-pyramid.md)). Each tier checks a distinct failure mode from a fast, wide base up to a high-assurance formal apex:

| Tier | Mechanism | Status | Reality Checked | Failure Mode Prevented |
| :--- | :--- | :--- | :--- | :--- |
| **1. Static, Lint & Snapshot Guards** | `Verify/{Hygiene,ModuleGraph,Lint}.lean`, `warningAsError`, `#guard_msgs` / `fail_if_success` | `Hygiene`, `ModuleGraph`, `warningAsError` implemented; `Lint` & `Snapshots` in Milestone 1 | Structural & elaboration integrity | Layer leaks, external deps in core, files `> 100` lines, bad `simp` normal forms, API breakage |
| **2. Fine-Grained Unit & Exhaustive Oracles** | `UnitTests/Unit/{Fields,Projective,Affine,Canonical}.lean` (`#guard` + native runner) | Partial (`F2`/`F3` law `#guard`); full primitive suites in Milestone 1 | Atomic operational correctness | Primitive edge cases (`0⁻¹`, `⟨0,0,0⟩`, degenerate `join p p`, `toAffine` on $z=0$, incidence degree $q+1$) |
| **3. Generative Properties & Falsification** | `UnitTests/Properties/` & `UnitTests/Falsification.lean` (`Plausible` over `F2`, `F3`, `F5`) | Planned (Milestone 1) | Seam 2 algorithmic-vs-relational equivalence & sharpness | Coordinate algorithms drifting from relational incidence semantics; false strengthenings passing without counterexamples |
| **4. Ledger-Bound Touchstones** | `UnitTests/Touchstones/GeometryCases.lean` + `Ledger/facts/*.md` (`lake exe RealizationsUnitTests`) | Implemented (`CHAR-001`, `CHAR-002`, `DESCENT-001`, `F2`/`F3` counts) | Classical geometric configurations & regression lock | Mis-specified definitions on multi-step configurations (complete quadrangles, parallel pencils); frontmatter/binding drift |
| **5. Kernel Proofs, Contracts & Multi-Kernel Apex** | `Proofs/`, `Verify/{AxiomAudit,Challenge,Solution}`, planned `lake comparator` + `lean4export`/`nanoda`/`lean4lean` | In-tree `AxiomAudit` & `Challenge`/`Solution` implemented; canonical bridge (M2), duality/Playfair (M3), multi-kernel replay (M4) | Universal logical soundness & zero single-kernel trust | Hidden axioms, `sorryAx`, `native_decide`, `noncomputable` leaks in `Realizations/`, vacuous axioms, single-kernel bugs |

### Runner Topology (`lake test` + Dual Executables)

Modeled on `lake exe CedarUnitTests` in `cedar-lean` and the unified `@[test_driver]` pattern in `phosphene/exact` and `phosphene/quantale`:
* `lake exe RealizationsUnitTests` executes Tiers 2–4 (unit suites, `Plausible` properties & falsification, and Ledger-bound touchstones).
* `lake exe RealizationsVerify` executes Tiers 1 & 5 (`Hygiene`, `ModuleGraph`, `Lint`, `AxiomAudit`, and `Challenge`/`Solution` contracts).
* `lake test` *(Milestone 1)* unifies Tiers 1→5 in a single offline command with 1-to-1 CI parity.

---

## 6. The Geometric Fact Ledger (`Ledger/`)

Echoing Kneebone's first historical stage—collecting concrete geometric facts as the empirical soil for rational deduction—`realizations` maintains a structured, machine-readable **Geometric Fact Ledger** governed by [`Ledger/SCHEMA.md`](../Ledger/SCHEMA.md) (see [ADR-002](records/ADR-002-geometric-fact-ledger-and-touchstone-promotion.md)). It provides a low-friction place to record concrete facts, structural distinctions, and configuration witnesses before formalizing them into theorems.

Each entry in `Ledger/facts/*.md` is a structured CommonMark document separating an **Outward Envelope** (YAML frontmatter validated via `InvariantStatic` with `extra="forbid"`) from its **Inward Semantic Reality** (CommonMark narrative, Hot Lookup Table, algebraic derivation, and promotion trace) across four categories (**`characteristic`**, **`hierarchy_descent`**, **`ideal_element`**, **`coordinatization`**):

```markdown
---
uri: realizations.ledger/char-001-fano-quadrangle-collinearity
id: CHAR-001
category: characteristic     # characteristic | hierarchy_descent | ideal_element | coordinatization
title: "Characteristic 2 Complete Quadrangle Diagonal Collinearity"
target_model: "Realizations.ProjectivePlane (FiniteFields.F2)"
status: formalized_test      # collected -> minimized -> formalized_test -> proved
bindings:
  unit_test: "UnitTests.GeometryCases.fano_diagonal_collinearity"
  theorem: null
references:
  semple_kneebone: "Chapter II, Section 1, p. 41; Chapter IV, Section 5, p. 92"
tags:
  - fano-plane
  - characteristic-2
---
# CHAR-001: Characteristic 2 Complete Quadrangle Diagonal Collinearity
## Hot Lookup Table: Configuration Elements
...
```

Other natural ledger entries include:

* **`hierarchy_descent`:** Distinguishing the line at infinity $H_\infty$ ($z = 0$) to descend from projective $\mathbb{P}^2$ to an affine chart $\mathbb{A}^2$, introducing parallelism and the ordinary-point domain ($X = x / z$, $Y = y / z$ for $z \neq 0$).
* **`ideal_element`:** Distinguishing real secant intersections, coincident tangent intersections, and complex conjugate intersections of a line and a conic.
* **`coordinatization`:** Distinguishing division-ring realizations (where Desargues's theorem holds without requiring commutativity) from field realizations (where commutativity is equivalent to Pappus's theorem), alongside non-Desarguesian incidence planes.

### Four-Stage Promotion Lifecycle

1. **`collected`:** A concrete geometric fact, configuration, or counterexample is logged with its synthetic expectation and algebraic witness.
2. **`minimized`:** The fact is reduced to an explicit, minimal coordinate configuration or finite-plane witness.
3. **`formalized_test`:** The witness is encoded as an executable check inside `UnitTests/GeometryCases.lean` (`bindings.unit_test` populated) and run via `lake exe RealizationsUnitTests`.
4. **`proved`:** The fact or witness is elevated into a machine-checked theorem or counterexample in `Proofs/` (`bindings.theorem` populated) and enforced by CI.

---

## 7. Independent Multi-Kernel Verification Pipeline (`Verify/`)

To protect the boundary between `Verify/Challenge.lean` (frozen public contract over `Theory/` and `Realizations/`) and `Verify/Solution.lean` (proof entrypoint discharging contracts via `Proofs/`), verification combines an **active in-tree gate** with a **planned multi-kernel replay gate** (complementary to Cedar VGD):

### Active Today (In-Tree Lean 4 Gate)
* **Axiom & Computability Audit (`Verify/AxiomAudit.lean`):** Introspects compiled `.olean` environments via `Lean.collectAxioms`, restricting dependencies strictly to the whitelist (`propext`, `Quot.sound`, `Classical.choice`) and rejecting `sorryAx` and unapproved axioms.
* **Challenge/Solution Contract Runner (`lake exe RealizationsVerify`):** Compiles `Verify/Challenge.lean` against `Verify/Solution.lean` and executes the verification gate in CI.

### Planned Target (Phase 3 — Independent Multi-Kernel Replay)
1. **Sandboxed Build (`lake` + `landrun`):** `lake comparator` compiles `Challenge` and `Solution` inside an isolated sandbox, preventing untrusted metaprogramming or build scripts from tampering with trusted specification files.
2. **Contract & Axiom Comparator:** `comparator` verifies exact structural equality of declaration names, types, universe levels, and safety annotations between `Challenge` and `Solution`, strictly rejecting `sorry`, custom axioms, and `native_decide` (`Lean.ofReduceBool`).
3. **Environment Export (`lean4export`):** Compiled `.olean` proof graphs are exported into a flat, language-neutral declaration format containing only raw kernel terms—completely bypassing the untrusted frontend, parser, and tactic engine.
4. **Multi-Kernel Replay:** The exported environment is independently re-checked across multiple distinct kernel implementations:
   * **Lean Official Kernel (C++, paranoid mode):** Replays exported terms without trusting the elaborator.
   * **`nanoda` (Rust):** Clean-room external Rust checker providing cross-language defense against C++ arithmetic or type-inference bugs.
   * **`lean4lean` (Lean 4):** Self-hosted Lean kernel implementation adding a third independent codebase to the consensus pool.

Once Phase 3 is wired into CI, a pull request clears the verification gate only when all configured checkers accept the exported proof graph without divergence.

---

## 8. Test-First Implementation Roadmap

### Completed Foundations (PR #1 – PR #3)
* Pinned Lean 4.36.0 (`lakefile.toml` with `warningAsError = true`), pure-`Init` core (`Theory/`, `Realizations/`, `Proofs/`), `≤ 100`-line micro-modules (`Realizations/FiniteFields/{Class,F2,F3}.lean`), and 5 executable touchstones in `lake exe RealizationsUnitTests`.
* Established `Ledger/SCHEMA.md`, `scripts/verify_ledger.py` (with real Lean symbol resolution and CI parity), and initial fact cards (`CHAR-001`, `CHAR-002`, `DESCENT-001`) at `formalized_test`.
* Implemented kernel-enforced `Verify/Hygiene.lean`, `Verify/ModuleGraph.lean`, `Verify/AxiomAudit.lean` (0 `sorryAx`, 0 `noncomputable` in `Realizations/`, `Verify.Solution` audited), and Option B `Verify/Challenge.lean` / `Solution.lean`.

### Next Milestones (Test-First Bottom-Up Pyramid — see [`docs/TESTING_DFT.md`](TESTING_DFT.md))
* **Milestone 1 — Pyramid Base (Tiers 1–3):** Add fine-grained `UnitTests/Unit/{Fields,Projective,Affine}.lean`, `Realizations/FiniteFields/F5.lean`, `Plausible` (isolated to `UnitTests/`) for Seam 2 cross-checks (`Properties.lean`) and active counterexample discovery (`Falsification.lean`), `#guard_msgs`/`fail_if_success` `Snapshots.lean`, `Verify/Lint.lean`, and unified `lake test` (`@[test_driver]`).
* **Milestone 2 — Computable Canonical Carrier & Soundness Bridge (Tiers 2 → 5):** Add `Realizations/Canonical.lean` (`ProjPoint F`, `ProjLine F`) with immediate Tier 2–3 test coverage, prove genuine `ProjectivePlane (ProjPoint F2/F3)` via `Proofs/FiniteReflection.lean`, add `Proofs/CounterModels.lean`, and upgrade `Verify/Challenge.lean`.
* **Milestone 3 — Synthetic Duality, Playfair's Axiom & Ledger Promotion (Tiers 4 → 5):** Prove general synthetic duality (`ProjectivePlane P L → ProjectivePlane L P`) and synthetic Playfair's axiom, add `Theory/Configurations.lean` (`FanoAxiom`), and promote `CHAR-001`, `CHAR-002`, and `DESCENT-001` from `formalized_test` → `proved`.
* **Milestone 4 — Coordinatization Configurations & Multi-Kernel Replay Apex (Tier 5+):** Add `DesarguesAxiom`, `PappusAxiom`, `COORD-001`/`IDEAL-001`, and integrate `lake comparator` (`landrun`), `lean4export`, `nanoda`, and `lean4lean` in CI.