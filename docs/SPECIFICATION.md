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

* **Lean 4 Core Environment (Minimal TCB):** The workspace depends strictly on Lean 4 core (`Init`) and lightweight utility libraries (`Batteries`), intentionally avoiding monolithic library dependencies. This keeps build times fast, native compilation practical, and the Trusted Computing Base (TCB) small enough to audit.

* **Precedence of Geometrical Content:** Synthetic incidence axioms in `Theory/` remain pure, coordinate-free, and genuinely geometric—preventing the formalization from collapsing into algebra dressed in geometrical phraseology.

* **Executable Realizations First:** Concrete algebraic models—beginning with finite projective planes such as the Fano plane $\mathbb{P}^2(\mathbb{F}_2)$ and $\mathbb{P}^2(\mathbb{F}_3)$—are written as total, computable Lean 4 definitions in `Type`. Running them directly validates that formal definitions match mathematical intent before general proof effort begins.

* **Zero Single-Kernel Trust:** Passing Lean's elaborator and default C++ kernel is necessary but not sufficient. Compiled proof graphs must clear sandboxed contract comparison and independent replay across multiple external checkers.

---

## 4. Repository Layout

```text
realizations/
├── lean-toolchain              # Pinned Lean 4 toolchain version
├── lakefile.toml               # Minimal Lake configuration (Init + Batteries)
├── Theory/                     # Synthetic projective theory & hierarchy
│   ├── Incidence.lean          # Abstract points, lines, incidence & duality
│   ├── Hierarchy.lean          # Projective, affine & Euclidean invariant layers
│   ├── Configurations.lean     # Desargues, Pappus, Fano & quadrangle axioms
│   └── Interface.lean          # Public challenge signatures & invariants
├── Realizations/               # Executable algebraic coordinate models
│   ├── FiniteFields.lean       # Computable finite-field arithmetic (F_2, F_3, F_q)
│   ├── ProjectivePlane.lean    # Homogeneous triads [x : y : z] over F_q
│   ├── AffineChart.lean        # Affine realizations A^2 via line at infinity z = 0
│   └── EuclideanChart.lean     # Euclidean invariants via circular points / metric
├── UnitTests/                  # Internal executable spec & model touchstones
│   ├── Main.lean               # Entrypoint for `lake exe RealizationsUnitTests`
│   └── GeometryCases.lean      # Finite incidence, collinearity & duality suites
├── Proofs/                     # Machine-checked formal theorems
│   ├── Duality.lean            # Synthetic duality & incidence invariants
│   └── Coordinatization.lean   # Correspondence between Theory and Realizations
├── Ledger/                     # Structured collection of concrete geometric facts
│   ├── schema.yaml             # Schema for geometric fact cards
│   └── facts/                  # Individual YAML/JSON witness cards
└── Verify/                     # Multi-kernel & contract audit harnesses
    ├── Challenge.lean          # Frozen public specification boundary
    ├── Solution.lean           # Checked realization & proof entrypoint
    └── ci_check.sh             # Sandboxed `lake comparator` + multi-kernel gate
```

---

## 5. The Three-Tier Verification Ladder

Verification in `realizations` proceeds through three ordered tiers. Each tier checks a distinct class of error that the other tiers cannot catch alone.

| Tier | Mechanism | Reality Checked | Failure Mode Prevented |
| :--- | :--- | :--- | :--- |
| **1. Model Validation** | `lake exe RealizationsUnitTests`, `#guard`, `example ... := rfl` | **Mathematical Intent** | Proving valid theorems against a mis-specified or vacuous definition. |
| **2. Proof Integrity** | `Proofs/` + `lake comparator` + Multi-Kernel Replay | **Logical Soundness** | Hidden axioms, `native_decide` bypasses, altered signatures, or single-kernel bugs. |
| **3. Fact & Configuration Testing** | `Ledger/` + Exhaustive / Property-Based Checks over Finite Models | **Algebraic Distinctions** | Overlooking characteristic-specific properties, ideal-element distinctions, or non-commutative configurations. |

### Tier 1: Internal Lean Unit Testing (`lake exe RealizationsUnitTests`)

Modeled directly on `lake exe CedarUnitTests` in `cedar-lean`, this executable Lean binary compiles the algebraic realizations and decidable incidence predicates to native code and runs concrete geometric edge cases directly inside the Lean runtime.

* Confirms that incidence, collinearity, cross-ratios, projective duality, and affine chart projections behave as intended on concrete finite spaces ($\mathbb{P}^2(\mathbb{F}_2)$, $\mathbb{P}^2(\mathbb{F}_3)$) *before* investing theorem-proving effort.
* Acts as a permanent regression lock whenever subtle boundary cases or characteristic-specific behaviors are discovered.

### Tier 2: Foundational Proof Integrity

Formal theorems in `Proofs/` quantify over the exact same definitions exercised in Tier 1. All proofs must clear the independent multi-kernel pipeline described in Section 7.

### Tier 3: Fact & Configuration Testing

Finite algebraic realizations allow exhaustive enumeration and property-based testing of configurations directly in Lean, testing general synthetic conjectures against concrete coordinate spaces to surface counterexamples and concrete structural distinctions early.

---

## 6. The Geometric Fact Ledger (`Ledger/`)

Echoing Kneebone's first historical stage—collecting concrete geometric facts as the empirical soil for rational deduction—`realizations` maintains a structured, machine-readable **Geometric Fact Ledger**. It provides a low-friction place to record concrete facts, structural distinctions, and configuration witnesses before formalizing them into theorems.

Each entry records a concrete fact across four primary categories (**`characteristic`**, **`hierarchy_descent`**, **`ideal_element`**, **`coordinatization`**) as a lightweight YAML card:

```yaml
id: CHAR-001
category: characteristic     # characteristic | hierarchy_descent | ideal_element | coordinatization
title: "Diagonal points of a complete quadrangle are collinear in P^2(F_2)"
synthetic_expectation: >
  In classical projective geometry over R or F_p (p > 2), the three diagonal
  points of a complete quadrangle are non-collinear (Fano's axiom), yielding
  distinct harmonic conjugates.
realization_fact: >
  Over F_2 (characteristic 2), 1 + 1 = 0 implies that the three diagonal points
  of every complete quadrangle are collinear, identifying harmonic conjugates.
target_model: "Realizations.ProjectivePlane (F_2)"
status: collected            # collected -> minimized -> formalized_test -> proved
witness: |
  Quadrangle vertices: [1:0:0], [0:1:0], [0:0:1], [1:1:1]
  Diagonal points:     [0:1:1], [1:0:1], [1:1:0]
  Collinearity line:   x + y + z = 0 (over F_2)
```

Other natural ledger entries include:

* **`hierarchy_descent`:** Distinguishing the line at infinity $H_\infty$ ($z = 0$) to descend from projective $\mathbb{P}^2$ to an affine chart $\mathbb{A}^2$, introducing parallelism and the ordinary-point domain ($X = x / z$, $Y = y / z$ for $z \neq 0$).
* **`ideal_element`:** Distinguishing real secant intersections, coincident tangent intersections, and complex conjugate intersections of a line and a conic.
* **`coordinatization`:** Distinguishing division-ring realizations (where Desargues's theorem holds without requiring commutativity) from field realizations (where commutativity is equivalent to Pappus's theorem), alongside non-Desarguesian incidence planes.

### Four-Stage Promotion Lifecycle

1. **`collected`:** A concrete geometric fact, configuration, or counterexample is logged with its synthetic expectation and algebraic witness.
2. **`minimized`:** The fact is reduced to an explicit, minimal coordinate configuration or finite-plane witness.
3. **`formalized_test`:** The witness is encoded as an executable check inside `UnitTests/GeometryCases.lean` and run via `lake exe RealizationsUnitTests`.
4. **`proved`:** The fact or witness is elevated into a machine-checked theorem or counterexample in `Proofs/` and enforced by CI.

---

## 7. Independent Multi-Kernel Verification Pipeline (`Verify/`)

To eliminate single-kernel trust and protect the boundary between `Challenge.lean` (public specification) and `Solution.lean` (realization and proofs), CI enforces a four-stage verification gate:

1. **Sandboxed Build (`lake` + `landrun`):** `lake comparator` compiles `Challenge` and `Solution` inside an isolated sandbox, preventing untrusted metaprogramming or build scripts from tampering with trusted specification files.
2. **Contract & Axiom Audit:** `comparator` verifies exact structural equality of declaration names, types, universe levels, and safety annotations between `Challenge` and `Solution`. Theorem dependencies are restricted to an explicit axiom whitelist (`propext`, `Quot.sound`, `Classical.choice`), strictly rejecting `sorry`, custom axioms, and `native_decide`.
3. **Environment Export (`lean4export`):** Compiled `.olean` proof graphs are exported into a flat, language-neutral declaration format containing only raw kernel terms—completely bypassing the untrusted frontend, parser, and tactic engine.
4. **Multi-Kernel Replay:** The exported environment is independently re-checked across multiple distinct kernel implementations:
   * **Lean Official Kernel (C++, paranoid mode):** Replays exported terms without trusting the elaborator.
   * **`nanoda` (Rust):** Clean-room external Rust checker providing cross-language defense against C++ arithmetic or type-inference bugs.
   * **`lean4lean` (Lean 4):** Self-hosted Lean kernel implementation adding a third independent codebase to the consensus pool.

A pull request clears the verification gate only when all configured checkers accept the exported proof graph without divergence.

---

## 8. Implementation Roadmap

### Phase 1: Core Environment & Synthetic Theory
* Initialize `realizations` with a pinned `lean-toolchain` and minimal `lakefile.toml` (`Init` + `Batteries`).
* Define the synthetic incidence plane, duality interface, and Projective Hierarchy layers in `Theory/Incidence.lean`, `Theory/Hierarchy.lean`, and `Theory/Interface.lean`.
* Wire `lake exe RealizationsUnitTests` with initial `#guard` and executable incidence suites over $\mathbb{P}^2(\mathbb{F}_2)$.

### Phase 2: Algebraic Realizations & Fact Ledger
* Implement computable finite fields ($\mathbb{F}_2$, $\mathbb{F}_3$, $\mathbb{F}_q$), homogeneous projective planes $\mathbb{P}^2(\mathbb{F}_q)$, and affine chart projections $\mathbb{A}^2$ ($z \neq 0$) in `Realizations/`.
* Establish `Ledger/schema.yaml` and seed initial fact cards covering characteristic $2$ properties, hierarchy descent ($z = 0$), ideal elements, and Desargues/Pappus coordinatization facts.
* Add validation checks ensuring every `formalized_test` card maps to a runnable test case in `UnitTests/`.

### Phase 3: Multi-Kernel CI Gate
* Configure `Verify/Challenge.lean` and `Verify/Solution.lean` with `lake comparator`.
* Integrate `lean4export`, `nanoda`, and `lean4lean` into GitHub Actions CI with strict axiom whitelisting.
* Document the promotion workflow from collected geometric fact cards to multi-kernel-verified theorems.