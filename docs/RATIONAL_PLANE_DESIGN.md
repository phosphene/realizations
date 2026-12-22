---
uri: realizations.docs/rational-plane-design
title: "Breaking the Finite-Field Barrier: Formalisms, Genealogies & Design Thinking for ℙ²(ℚ)"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: accepted
updated: 2026-12-22
tags:
  - literate-design
  - rational-plane
  - computable-field
  - plain-data-law
  - constructivity
  - wedderburn
  - avigad
  - semple-kneebone
  - collineation
---

# Breaking the Finite-Field Barrier: Formalisms, Genealogies & Design Thinking for $\mathbb{P}^2(\mathbb{Q})$

> *"Because a general theory of finite strings of symbols is all that is needed to work with expressions, a syntactic perspective provides a means of studying mathematical reasoning — including the use of infinitary objects and methods — without importing strong mathematical presuppositions at the outset."*  
> — **Jeremy Avigad**, *Mathematical Logic and Computation* (Cambridge University Press, 2022)

> *"Mathematics, then, is concerned with abstract systems of various kinds... We do not, of course, always have to go all the way back to everyday experience for a realization of a mathematical formalism, since one is usually provided, as in the arithmetical example already considered, by a more concrete part of mathematics itself."*  
> — **J. G. Semple & G. T. Kneebone**, *Algebraic Projective Geometry* (Oxford University Press, 1952)

This literate design document records the mathematical formalisms, intellectual genealogies, rejected alternatives, and standards rehearsal behind extending `phosphene/realizations` from finite Galois planes ($\mathbb{P}^2(\mathbb{F}_2)$, $\mathbb{P}^2(\mathbb{F}_3)$, $\mathbb{P}^2(\mathbb{F}_5)$) to the **infinite, characteristic-zero, ordered rational projective plane $\mathbb{P}^2(\mathbb{Q})$**—strictly within pure Lean 4 `Init`, with **`0 Classical.choice`**, **`0 noncomputable`** in `Realizations/`, and full Lean 4 `module` isolation.

---

## Hot Lookup Table

| Architectural Concept | Intellectual / Mathematical Genealogy | Target Module | Primary Invariant |
| :--- | :--- | :--- | :--- |
| General vs. Finite Field Split | Algebraic abstraction (`ComputableField` ⊥ finiteness) | `Realizations/Field.lean` & `Realizations/FiniteFields/Class.lean` | Zero dummy `all := []`; `Realizations` DAG depth `≤ 3` |
| Plain-Data Fractions (`Rational`) | Descartes's label systems; Cedar Plain-Data Law (`ADR-006`) | `Realizations/Rational.lean` | Pure `Type`, `0 Prop` fields, `0 noncomputable`, total ops + order |
| Extrinsic Reduced Carrier (`ReducedRational`) | `PointCoordinates` / `HomogeneousPoint` symmetry (`ADR-009`) | `Proofs/Algebra/Rational.lean` | Extrinsic `{ q // isReduced q = true }`, `0 Classical.choice` |
| Cross-Multiplication Bridge | Constructive Euclidean GCD (`Nat.Coprime` + `Nat.dvd_antisymm`) | `Proofs/Algebra/Rational.lean` | Field axioms proved via `Int` ring algebra, zero GCD clutter |
| Parametric 5-Theorem Harvest | Metric-free Grassmann algebra & von Staudt polarity (`ADR-009`, `ADR-011`) | `Proofs/RationalPlane.lean` | Zero duplicated projective proofs; `Proofs` public DAG depth `≤ 5` |
| `Proofs`-Free Contract Transfer | Synthetic `Collineation I J` (`Theory/Polarity.lean`, `ADR-011`) | `Verify/Challenge.lean` & `Verify/Solution.lean` | `Challenge.lean` imports zero `Proofs`; auto-discovered by `MultiKernel` |
| Infinite-Carrier Testing | Generalized AWS Cedar DRT (bounded sampling + falsification) | `UnitTests/Unit/Rational.lean` & `UnitTests/Properties/RationalProps.lean` | Bounded `Plausible` + Pythagorean conic witness `[3:4:5]` + raw-fraction falsification |

---

## 1. Intellectual Genealogy: Why $\mathbb{P}^2(\mathbb{Q})$ Is the Necessary Gateway

Up through `ADR-011`, every concrete realization in `phosphene/realizations` lives over a finite Galois field ($\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$). Those three models suffice to establish two-sided syntactic independence for every **characteristic-2 vs. odd-characteristic** bifurcation—both `FanoAxiom` (`ADR-007`, `ADR-009`) and `Polarity.IsOvalConic` (`ADR-011`).

Yet the deeper layers of Hilbert's and Semple & Kneebone's independence hierarchy remain structurally unreachable inside finite fields:

$$\mathrm{ProjectivePlane} \;\supsetneq\; \mathrm{Desarguesian} \;\supsetneq\; \mathrm{Pappian} \;\supsetneq\; \mathrm{Fano\text{-}Pappian}.$$

1. **Wedderburn's Little Theorem (1905) — Why Finite Models Cannot Separate Pappus from Desargues:**
   Every finite division ring is necessarily commutative. Consequently, *no* finite Desarguesian projective plane can refute `PappusAxiom`. Separating `Pappus` from `Desargues` mathematically compels us to cross into an **infinite** coordinatizing ring—specifically Hamilton's rational quaternions $\mathbb{H}_{\mathbb{Q}}$, built directly over $\mathbb{Q}$.
2. **Moulton's Non-Desarguesian Plane (1902) — Why Order on $\mathbb{Q}$ Unlocks Non-Desarguesian Geometry:**
   The simplest non-Desarguesian projective plane that shares the *exact same point carrier* as the standard plane (directly exercising `ADR-010`'s `structure`-over-`class` architecture!) bends lines of negative slope as they cross the $x$-axis. That construction requires only an **ordered field**—and $\mathbb{Q}$ is the smallest, constructively exact ordered field.
3. **Semple & Kneebone's Characteristic-Zero Grounding Without Real Analysis:**
   $\mathbb{Q}$ is the prime field of characteristic $0$: it carries the classical Euclidean Pythagorean conic $x^2 + y^2 = z^2$ (rational points like $[3:4:5]$ and $[5:12:13]$) and an infinite pencil of lines without importing real-analytic completeness, Cauchy sequences, Dedekind cuts, or `Classical.choice`.
4. **Avigad's Finite Syntax for Infinitary Domains:**
   Every element of the infinite field $\mathbb{Q}$ is represented as a finite symbolic pair $(n, d) \in \mathbb{Z} \times \mathbb{N}$ manipulated by finite Euclidean division (`Nat.gcd`). We thus study an infinite projective plane while preserving our exact constructive TCB (`Init` only, `[propext, Quot.sound]`, independently replayed across 6 kernels).
5. **Exposing a Hidden Finite-Field Coupling in Our Own Codebase:**
   Our existing `ComputableField` class in `Realizations/FiniteFields/Class.lean` bundles `all : List F` and `char : Nat` alongside `+`, `*`, and `inv`—even though `LawfulField`, `incidentBool`, `join`, `meet`, `normalize`, and every theorem in `Proofs/Projective/` never mention `all`. Building $\mathbb{P}^2(\mathbb{Q})$ forces that accidental coupling out into the open and cleans the interface cleanly.

---

## 2. Formalisms (Mathematical & Type-Theoretic Specification)

### 2.1 Interface Factorization: $\Sigma_{\mathrm{Field}} \hookrightarrow \Sigma_{\mathrm{FinField}}$

We factor the operational field signature into two clean algebraic layers:

$$\Sigma_{\mathrm{Field}}(F) = \bigl(\mathrm{Inhabited},\, 0,\, 1,\, +,\, \cdot,\, -,\, -_{\mathrm{bin}},\, /,\, \mathrm{inv},\, \mathrm{DecidableEq},\, \mathrm{isZero}\bigr)$$
$$\Sigma_{\mathrm{FinField}}(F) = \Sigma_{\mathrm{Field}}(F) \;\cup\; \bigl(\mathrm{all} : \mathrm{List}\;F,\; \mathrm{char} : \mathbb{N}\bigr).$$

In Lean 4:
- **`Realizations/Field.lean`** (Layer 1c, DAG depth `0`): defines `class ComputableField (F : Type)` carrying strictly $\Sigma_{\mathrm{Field}}(F)$.
- **`Realizations/FiniteFields/Class.lean`** (Layer 1c, DAG depth `1`): defines `class FiniteComputableField (F : Type) extends ComputableField F` carrying `all`, `char`, and the polymorphic exhaustive reflection oracle `FiniteComputableField.checkLaws`.
- **`Realizations/ProjectivePlane.lean`**: keeps `isNonZero`, `incidentBool`, `join`, `meet`, `collinearBool`, `concurrentBool`, and `normalize` polymorphic over `[ComputableField F]`, restricting only the finite enumeration helpers `allPoints` and `allLines` (and `unitConicPoints` in `Realizations/Conic.lean`) to `[FiniteComputableField F]`.
- **`Proofs/Algebra/LawfulField.lean`**: depends **only** on `Realizations.Field` (moving `LawfulField.ofCheckLaws` into `Proofs/Algebra/FiniteFields.lean`, where `FiniteComputableField` is actually used).

#### Natural Language Gloss
A general computable field knows how to add, multiply, invert, and test equality—nothing else. Only a *finite* computable field knows how to enumerate its entire universe in a list. Splitting those two interfaces lets finite fields keep their exhaustive `checkLaws` reflection while allowing infinite fields like $\mathbb{Q}$ to plug directly into the entire projective coordinate and proof stack.

---

### 2.2 Plain-Data Fractions vs. Extrinsic Reduced Carrier

Following our **Plain-Data Law** and mirroring the exact separation between raw `PointCoordinates F` (`Realizations/`) and certified `HomogeneousPoint F` (`Proofs/`), we split rational numbers cleanly across Layer 1c and Layer 3:

1. **Raw Wire Carrier (`Realizations/Rational.lean` — Layer 1c, `0 Prop` fields, `0 noncomputable`):**
   $$\mathcal{F} \triangleq \{ (n, d) \mid n \in \mathbb{Z},\; d \in \mathbb{N} \}, \qquad \mathrm{deriving}\;\mathrm{DecidableEq},\,\mathrm{Repr},\,\mathrm{Inhabited}.$$
   Define the total canonical reduction map $\nu : \mathbb{Z} \times \mathbb{N} \to \mathcal{F}$ by:
   $$\nu(n, d) \triangleq \begin{cases} (0, 1) & \text{if } d = 0 \lor n = 0, \\ \bigl(n / g,\; d / g\bigr) & \text{otherwise, where } g = \gcd(|n|, d). \end{cases}$$
   Define total operations on $\mathcal{F}$ (all outputting canonical reduced fractions via $\nu$):
   $$(n_1, d_1) + (n_2, d_2) \triangleq \nu(n_1 d_2 + n_2 d_1,\; d_1 d_2), \qquad (n_1, d_1) \cdot (n_2, d_2) \triangleq \nu(n_1 n_2,\; d_1 d_2),$$
   $$-(n, d) \triangleq \nu(-n, d), \qquad \mathrm{inv}(n, d) \triangleq \begin{cases} (0, 1) & \text{if } n = 0 \lor d = 0, \\ \nu(\mathrm{sgn}(n)\cdot d,\; |n|) & \text{otherwise.} \end{cases}$$
   Equip $\mathcal{F}$ with the computable canonicality predicate:
   $$\mathrm{isReduced}(n, d) \triangleq (d > 0) \;\land\; (\gcd(|n|, d) = 1),$$
   and total decidable order predicates $q_1 \le q_2 \iff n_1 d_2 \le n_2 d_1$ (on positive denominators), preparing the exact hook needed for future ordered / Moulton geometry.

2. **Extrinsic Certified Field Carrier (`Proofs/Algebra/Rational.lean` — Layer 3, `0 Classical.choice`):**
   $$\mathbb{Q}_{\mathrm{red}} \triangleq \bigl\{ q : \mathcal{F} \;\big|\; \mathrm{isReduced}(q) = \mathrm{true} \bigr\} \qquad (\texttt{ReducedRational}).$$
   Note that for $(0, d)$, $\gcd(0, d) = d$, so $\mathrm{isReduced}(0, d) = \mathrm{true} \iff d = 1$; thus zero has the **unique** reduced representative $(0, 1)$, and every reduced rational has a **unique** canonical pair $(n, d)$ with $d > 0$ and $\gcd(|n|, d) = 1$.

#### Natural Language Gloss
Just as raw homogeneous triples `(x, y, z)` allow `(0, 0, 0)` and scaling duplicates `(1, 0, 0) ≠ (2, 0, 0)`, raw fraction pairs `(num, den)` allow `(1, 0)` and unreduced duplicates `(2, 4) ≠ (1, 2)`. Keeping `Rational` flat and proof-free in `Realizations/` preserves fast native execution and `Plausible` testing, while `ReducedRational` in `Proofs/` enforces canonical uniqueness extrinsically—with zero `Prop` fields leaking into Layer 1c.

---

### 2.3 The Two-Lemma Cross-Multiplication Architecture (Zero-GCD Field Proofs)

Proving field associativity and distributivity directly on GCD-normalized fractions is notoriously messy if you unfold `Nat.gcd` inside every axiom. Instead, we isolate **all** number theory into two foundational lemmas in `Proofs/Algebra/Rational.lean`:

1. **Lemma 1 (Cross-Multiplication Characterization of Equality):**
   $$\forall a, b \in \mathbb{Q}_{\mathrm{red}}, \qquad a = b \iff a.\mathrm{num} \cdot b.\mathrm{den} = b.\mathrm{num} \cdot a.\mathrm{den}.$$
   *Constructive proof sketch (`0 Classical.choice`):*
   From $a.\mathrm{num}\cdot b.\mathrm{den} = b.\mathrm{num}\cdot a.\mathrm{den}$, take absolute values: $|a.\mathrm{num}| \cdot b.\mathrm{den} = |b.\mathrm{num}| \cdot a.\mathrm{den}$.
   Since $a.\mathrm{den} \mid |a.\mathrm{num}| \cdot b.\mathrm{den}$ and $\gcd(a.\mathrm{den}, |a.\mathrm{num}|) = 1$, Euclid's lemma (`Nat.Coprime.dvd_of_dvd_mul_left`) gives $a.\mathrm{den} \mid b.\mathrm{den}$.
   Symmetrically, $b.\mathrm{den} \mid a.\mathrm{den}$.
   By antisymmetry of divisibility (`Nat.dvd_antisymm`), $a.\mathrm{den} = b.\mathrm{den}$.
   Since $a.\mathrm{den} > 0$, cancelling the non-zero integer factor $(a.\mathrm{den} : \mathbb{Z})$ yields $a.\mathrm{num} = b.\mathrm{num}$. $\square$

2. **Lemma 2 (Denominator-Clearing Homomorphism for $\nu$):**
   $$\forall (n : \mathbb{Z})\,(d : \mathbb{N}),\quad d \neq 0 \implies \mathrm{isReduced}(\nu(n, d)) = \mathrm{true} \;\land\; \nu(n, d).\mathrm{num} \cdot d = n \cdot \nu(n, d).\mathrm{den}.$$
   *Constructive proof sketch:*
   If $n = 0$, both sides equal $0$. Otherwise $g = \gcd(|n|, d) > 0$ divides both $|n|$ and $d$, so $(n / g)\cdot(g \cdot (d / g)) = (g \cdot (n / g))\cdot(d / g)$ and $\gcd(|n|/g, d/g) = 1$. $\square$

**Payoff:** With Lemmas 1 and 2 in hand, every single axiom of `LawfulField ReducedRational` (`add_comm`, `add_assoc`, `add_zero`, `add_neg_cancel`, `mul_comm`, `mul_assoc`, `mul_one`, `left_distrib`, `mul_inv_cancel`) reduces in **2–4 lines** to elementary integer ring arithmetic (`Int.mul_comm`, `Int.mul_assoc`, `Int.mul_add`, `ac_rfl`)—never touching `Nat.gcd` again.

---

### 2.4 Zero-Duplication Parametric Harvest & `Collineation` Contract Bridge

Because every theorem in `Proofs/Projective/` is parametric over `[ComputableField F] [LawfulField F]`, certifying `LawfulField ReducedRational` plus `two_ne_zero_rat : (1 + 1 : ReducedRational) ≠ 0` immediately harvests **five universal theorems on infinite $\mathbb{P}^2(\mathbb{Q})$** with **zero new projective proof work**:

1. `IsProjectivePlane (homogeneousIncidence ReducedRational)`
2. `FanoAxiom (homogeneousIncidence ReducedRational)`
3. `DesarguesAxiom (homogeneousIncidence ReducedRational)`
4. `PappusAxiom (homogeneousIncidence ReducedRational)`
5. `(unitPolarity ReducedRational).IsOvalConic` (with `isAbsolutePoint p ↔ unitConicBool p.val = true`)

#### Preserving `Verify/Challenge.lean`'s Zero-`Proofs` Boundary via `Collineation`

A subtle architectural constraint arises at the contract boundary: `Verify/Challenge.lean` imports strictly `Theory/`, `Spec/`, and `Realizations/`—never `Proofs/`. Yet `ComputableField ReducedRational` requires the reduction-closure proof (`isReduced (add p q) = true`), which lives in `Proofs/Algebra/Rational.lean`.

Rather than weakening `Realizations/` (by smuggling `Prop` proofs into Layer 1c) or weakening `Verify/Challenge.lean` (by importing `Proofs/`), we use **PR #13's synthetic `Collineation` (`Theory/Polarity.lean`)**:

```text
  Proofs/RationalPlane.lean                      Verify/Challenge.lean (0 Proofs imports)
  ─────────────────────────                      ────────────────────────────────────────
  homogeneousIncidence ReducedRational   ──≃──►  rationalIncidence
    Point := { p : PointCoordinates                Point := { p : PointCoordinates Rational //
                     ReducedRational //                       isCanonicalPoint p = true ∧
               isCanonicalPoint p = true }                    isReduced p.x ∧ isReduced p.y ∧ isReduced p.z }
```

The coordinate-unpacking bijection $f : \mathrm{Collineation}\;(\mathrm{homogeneousIncidence}\;\mathbb{Q}_{\mathrm{red}})\;\mathrm{rationalIncidence}$ preserves `incidentBool` identically and transfers all five universal properties (`IsProjectivePlane`, `FanoAxiom`, `DesarguesAxiom`, `PappusAxiom`, and `Polarity` + `IsOvalConic`) cleanly onto the frozen contract carrier `rationalIncidence` in `Verify/Challenge.lean`. `lake exe RealizationsMultiKernel` automatically discovers the new contract (`16 → 17`) with zero harness edits.

---

## 3. Design Thinking: Rejected Alternatives & Trade-Offs

| Alternative | Why It Is Tempting | Why We Reject It (Standard Violated) |
| :--- | :--- | :--- |
| **1. Proof-carrying `Rat` inside `Realizations/Rational.lean`** (like `Std.Rat` / Mathlib `Rat`) | Avoids distinguishing `Rational` from `ReducedRational` and avoids the `Collineation` unpack in `Challenge.lean`. | **Violates Plain-Data Law & Layer-1c purity:** injects `den ≠ 0` and `Coprime` `Prop` fields plus reduction proofs directly into proof-free `Realizations/`. |
| **2. `Quotient` over `Int × PosNat`** | Avoids choosing a canonical representative or writing `Nat.gcd`. | **Violates Executability & DFT:** quotients obstruct native `DecidableEq`, `Repr`, and `Plausible` execution in `Realizations/` and `UnitTests/`. |
| **3. Keeping `all : List F` on `ComputableField` with dummy `all := []` for `Rational`** | Zero refactor to `FiniteFields/Class.lean`. | **Violates Zero-Magic Law & Honest Types:** a silent empty `all` makes `allPoints Rational` return a bogus 1-point list and turns a compile-time boundary into a silent runtime lie. |
| **4. Chosen Design:** `Field.lean` ⊥ `FiniteFields/Class.lean`, plain-data `Rational` + extrinsic `ReducedRational`, `Collineation` bridge | Every layer preserves its exact invariant; mirrors `PointCoordinates` / `HomogeneousPoint`; cleanly exposes ordered `Rational` for future Moulton & $\mathbb{H}_{\mathbb{Q}}$. | Small one-time interface split (`FiniteComputableField`) and a ~15-line `Collineation` transfer—both high-clarity, low-churn, and mathematically idiomatic. |

---

## 4. Returnability & Generalized DRT on an Infinite Carrier

For finite planes ($\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$), `Spec.FiniteIncidence` serves as an exhaustive relational oracle (`allPoints` / `allLines`). On infinite $\mathbb{P}^2(\mathbb{Q})$, exhaustive enumeration no longer exists—so returnability generalizes naturally to **exact touchstones + bounded-rational property testing** in `UnitTests/`:

1. **Tier 2 Unit & `#guard` Oracles (`UnitTests/Unit/Rational.lean`):**
   - Arithmetic edge cases (`0⁻¹ = 0`, `a / 0 = 0`, sign normalization `(-2)/4 = -1/2`, `(-3)/(-6) = 1/2`), `isReduced` preservation, and concrete geometric checks over $\mathbb{Q}$—including classical Pythagorean points `[3:4:5]` and `[5:12:13]` on `unitConicBool` and their tangents via `unitPolarLine`.
2. **Tier 3a Bounded-Rational `Plausible` Properties (`UnitTests/Properties/RationalProps.lean`):**
   - Generators `SampleRational` (reduced fractions with bounded integer numerator/denominator), `SampleRatPoint`, and `SampleRatLine`.
   - Verifies field laws, `isReduced` closure, bilinear scaling invariance, `join`/`meet` incidence, `toAffine ∘ toProjective`, `unitPolarity` reciprocity & involution, and randomized complete-quadrangle non-collinearity (`Fano`) directly on $\mathbb{P}^2(\mathbb{Q})$.
3. **Tier 3b Active Counterexample Falsification (`UnitTests/Properties/Falsification.lean`):**
   - Asserts that `Plausible` actively discovers unreduced duplicates (`⟨2, 4⟩ ≠ ⟨1, 2⟩`) and zero denominators (`⟨1, 0⟩`) in raw `Rational`—demonstrating operationally why Layer 3 certifies `ReducedRational`.

---

## 5. Pre-Flight Standards Rehearsal (Four Legibility Laws & 2D Modularity)

| Standard / Law | Pre-Flight Check for $\mathbb{P}^2(\mathbb{Q})$ |
| :--- | :--- |
| **Cold-Read Law** | Every new file (`Realizations/Field.lean`, `Realizations/Rational.lean`, `Proofs/Algebra/Rational.lean`, `Proofs/RationalPlane.lean`) stays cohesive (`~60–140` lines, `≤ 160` hard ceiling) with named intermediate lemmas (`eq_iff_cross_mul`, `mkNormalized_cross_mul`). |
| **Plain-Data Law** | `Realizations/Rational.lean` has zero `Prop` fields, zero proofs, zero tactics, and `0 noncomputable`. |
| **Zero-Magic Law** | `ComputableField` / `FiniteComputableField` / `LawfulField` stay strictly algebraic `class`es; `rationalIncidence` is an explicit bundled `IncidenceStructure`; `Proofs/RationalPlane.lean` uses private `import`s for all proof helpers. |
| **Returnability-Before-Generality Law** | Introduces strictly *one* new infinite carrier ($\mathbb{Q}$) to break the finite-field boundary—deferring Moulton and $\mathbb{H}_{\mathbb{Q}}$ until their respective questions pull them in. |
| **2D Modularity & `module` Budgets** | Zero internal barrel imports; `Realizations` DAG depth remains `≤ 3`; `Proofs` public interface DAG depth remains `≤ 5` and total depth `≤ 10`. |
| **Strict Constructivity & 6-Kernel Replay** | `0 Classical.choice` (`[propext, Quot.sound]`), `0 sorryAx`, auto-discovered by `lake exe RealizationsMultiKernel` across all 6 independent kernels. |
