---
uri: realizations.docs/demonstrations-and-formalizations
title: "Formal Demonstrations: Syntactic Primacy, Semantic Illumination, and Returnable Grounding"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: living
updated: 2026-12-18
tags:
  - demonstrations
  - formalization
  - avigad
  - semple-kneebone
  - fano-plane
  - returnability
  - desargues
  - pappus
---

# Formal Demonstrations: Syntactic Primacy, Semantic Illumination, and Returnable Grounding

This companion document records the five core technical demonstrations establishing the practical operation of the methodological addendum in `realizations`.

---

## Demonstration 1: Semantic Illumination of Syntactic Independence (`CHAR-001`)

Under Avigad's syntactic primacy, the traditional model-theoretic hierarchy is inverted: **we construct and evaluate concrete models specifically to establish syntactic non-derivability theorems over formal deductive systems.**

### Formalization
Let $\mathcal{L}_{\text{geom}}$ be the formal language of synthetic incidence geometry over signatures for points $P$, lines $L$, and incidence relation $I \subseteq P \times L$.
Let $\Sigma_{\text{Incidence}}$ denote the core axioms of a projective plane:
1. **Line determination:** $\forall p_1, p_2 \in P, \; p_1 \neq p_2 \implies \exists! \ell \in L, \; I(p_1, \ell) \land I(p_2, \ell)$.
2. **Line intersection:** $\forall \ell_1, \ell_2 \in L, \; \ell_1 \neq \ell_2 \implies \exists! p \in P, \; I(p, \ell_1) \land I(p, \ell_2)$.
3. **Quadrangle non-degeneracy:** $\exists p_1, p_2, p_3, p_4 \in P$, no three collinear.

Let $\varphi_{\text{Fano}}$ denote Fano's Axiom:
$$\varphi_{\text{Fano}} \triangleq \forall \text{ complete quadrangles } Q = (A,B,C,D), \quad \neg \text{Collinear}(\text{diag}_1(Q), \text{diag}_2(Q), \text{diag}_3(Q)).$$

In `Realizations/ProjectivePlane.lean`, we construct the concrete finite realization $\mathcal{M}_{\text{Fano}} = \mathbb{P}^2(\mathbb{F}_2)$:
1. **Model Satisfaction:** Exhaustive evaluation shows $\mathcal{M}_{\text{Fano}} \models \Sigma_{\text{Incidence}}$.
2. **Countermodel Witness:** In `UnitTests/GeometryCases.lean`, consider the complete quadrangle with vertices:
   $$A = [1:0:0], \quad B = [0:1:0], \quad C = [0:0:1], \quad D = [1:1:1].$$
   Its three diagonal points are:
   $$P = AB \cap CD = [1:1:0], \quad Q = AC \cap BD = [1:0:1], \quad R = AD \cap BC = [0:1:1].$$
   In $\mathbb{F}_2$, because $1 + 1 = 0$:
   $$1(1) + 1(1) + 1(0) = 0, \quad 1(1) + 1(0) + 1(1) = 0, \quad 1(0) + 1(1) + 1(1) = 0.$$
   All three diagonal points satisfy $x + y + z = 0$. Hence:
   $$\mathcal{M}_{\text{Fano}} \models \neg \varphi_{\text{Fano}}.$$
3. **Syntactic Metatheorem:** By soundness of Lean 4 kernel inference rules $\mathcal{R}$:
   $$\Sigma_{\text{Incidence}} \nvdash_{\mathcal{R}} \varphi_{\text{Fano}}.$$

### Natural Language Gloss
Fano's axiom asserts that complete quadrangle diagonals never meet on a line. Instead of debating whether Fano's axiom is "universally true in geometry," we run our executable model of $\mathbb{P}^2(\mathbb{F}_2)$. The code evaluates to true on the collinearity check, which mathematically proves that no proof of Fano's axiom can ever be derived from the bare incidence axioms, no matter how clever the proof tactics.

---

## Demonstration 2: The Principle of Returnability ($\mathrm{Ret}$)

Returnability transforms Semple and Kneebone's concrete realizations from passive historical illustrations into an active verification loop.

### Formalization
Let $\Sigma_{\text{Proj}}$ be the abstract synthetic theory in `Theory/Incidence.lean`. A **Returnability Map** is a computable specialization:
$$\mathrm{Ret} : (\Sigma_{\text{Proj}}, \varphi) \longmapsto (\mathcal{M}_0, \varphi_{\mathcal{M}_0})$$
where $\mathcal{M}_0 = \mathbb{P}^2(\mathbb{F}_2)$ and $\varphi_{\mathcal{M}_0}$ is a decidable predicate:
$$\text{eval}_{\mathcal{M}_0} : \text{Instance}(\mathcal{M}_0) \longrightarrow \{\text{true}, \text{false}\}.$$

The engineering lifecycle enforces a three-phase cycle:
1. **Descent (Return):** Project abstract proposition $\varphi$ (e.g., "every two lines meet at a point") down to $\mathcal{M}_0$.
2. **Touch and Test:** Execute `lake exe RealizationsUnitTests`. Over all $\binom{7}{2} = 21$ pairs of lines in $\mathbb{P}^2(\mathbb{F}_2)$, compute their cross-product meet and verify $|\ell_1 \cap \ell_2| = 1$ in $100\%$ of cases.
3. **Ascent:** Having confirmed non-vacuity and algorithmic correctness on concrete ground, ascend to `Proofs/` to construct the formal derivation $\Sigma_{\text{Proj}} \vdash_{\mathcal{R}} \varphi$.

### Natural Language Gloss
You never write general theorems in a vacuum. Before proving that two abstract lines always intersect, you descend to a finite plane where lines are concrete bitvectors, run every possible intersection through the Lean compiler, and confirm that your definition doesn't contain a hidden division-by-zero or empty-case flaw. Once you touch the concrete ground and confirm it holds, you ascend to write the abstract proof.

---

## Demonstration 3: Descartes's Structure-Reflecting Labels as Algorithmic Data

Avigad's computational justification—that expressions are data acted on by algorithms—explains why Cartesian coordinates serve as automated testing engines.

### Formalization
In `Theory/`, incidence is an uninterpreted predicate $I : P \to L \to \text{Prop}$.
In `Realizations/`, Descartes's coordinate realization maps elements to algebraic data types:
$$\rho_P : P \to \left(\mathbb{F}_q^3 \setminus \{(0,0,0)\}\right) / \sim, \qquad \rho_L : L \to \left(\mathbb{F}_q^3 \setminus \{(0,0,0)\}\right) / \sim.$$
Points are homogeneous triads $[x : y : z]$ and lines are dual triads $[a : b : c]$.
Incidence is defined as an algorithmic reduction:
$$\text{inc}_{\text{alg}}([x : y : z], [a : b : c]) \triangleq (a \cdot x + b \cdot y + c \cdot z \stackrel{?}{=} 0).$$

In Lean 4, this computes natively in `Type`:
```lean
def incident (p : HomogeneousPoint F) (l : HomogeneousLine F) : Bool :=
  (l.a * p.x + l.b * p.y + l.c * p.z) == 0
```
Over $\mathbb{F}_2$, checking whether $[1:1:0]$ lies on $[1:1:1]$ reduces in a single step:
$$\text{incident}([1:1:0], [1:1:1]) \twoheadrightarrow (1\cdot 1 + 1\cdot 1 + 1\cdot 0 == 0) \twoheadrightarrow (0 == 0) \twoheadrightarrow \text{true}.$$

### Natural Language Gloss
Descartes's stroke of genius was replacing arbitrary names with numbers that carry their own algebraic laws. In Lean 4, those numbers are finite data types. The sentence "point $p$ lies on line $\ell$" stops being an abstract mystery and becomes an arithmetic check that the compiler evaluates in nanoseconds.

---

## Demonstration 4: Finite Syntax Eliminating Infinitary Limits ($z = 0$)

Avigad's foundational justification notes that finite syntax allows the study of infinitary concepts without importing topological presuppositions. Projective geometry provides the textbook instance.

### Formalization
In Euclidean geometry, parallelism requires an infinitary limit: "two lines are parallel if their intersection point recedes to infinity."
In projective geometry, limits are replaced by finite algebraic syntax:
1. **Projective Plane:** Triads $[x : y : z] \neq [0 : 0 : 0]$ over any field $K$.
2. **Ordinary Affine Chart:**
   $$\mathbb{A}^2(K) \triangleq \{ [x : y : z] \in \mathbb{P}^2(K) \mid z \neq 0 \}, \quad X = \frac{x}{z}, \; Y = \frac{y}{z}.$$
3. **Line at Infinity ($H_\infty$):**
   $$H_\infty \triangleq \{ [x : y : z] \in \mathbb{P}^2(K) \mid z = 0 \}.$$
4. **Parallelism as Decidable Algebraic Intersection:**
   Two distinct affine lines $a_1 X + b_1 Y + c_1 = 0$ and $a_2 X + b_2 Y + c_2 = 0$ homogenize to lines $\ell_1, \ell_2$. Their unique projective meet is:
   $$p = \ell_1 \times \ell_2 = [b_1 c_2 - b_2 c_1 : c_1 a_2 - c_2 a_1 : a_1 b_2 - a_2 b_1].$$
   Parallelism is simply:
   $$\text{Parallel}(\ell_1, \ell_2) \iff p \in H_\infty \iff a_1 b_2 - a_2 b_1 = 0.$$

### Natural Language Gloss
Euclidean geometry made parallelism feel like an infinite process where lines run forever without touching. Projective geometry turns parallelism into a finite check: do the two lines intersect on the line $z = 0$? By representing infinity as an ordinary algebraic equation, we can reason about points at infinity using simple arithmetic with zero calculus or topology.

---

## Demonstration 5: The Four Ledger Categories as Syntactic Diagnostics

Each category in `Ledger/facts/` acts as an Avigad-style semantic diagnostic of our syntactic theory:

1. **`characteristic`:** Concrete models over $\mathbb{F}_2$ vs. $\mathbb{F}_3$ prove the syntactic independence of Fano's axiom:
   $$\Sigma_{\mathrm{Incidence}} \nvdash_{\mathcal{R}} \varphi_{\mathrm{Fano}}.$$
2. **`coordinatization`:** Models over non-commutative division rings $D$ (e.g., Quaternions $\mathbb{H}$) vs. commutative fields $K$ prove the syntactic independence of Pappus's theorem from Desargues's theorem:
   $$\Sigma_{\mathrm{Incidence}} \cup \{ \varphi_{\mathrm{Desargues}} \} \nvdash_{\mathcal{R}} \varphi_{\mathrm{Pappus}}.$$
3. **`hierarchy_descent`:** Distinguishing $H_\infty : z = 0$ demonstrates how breaking projective symmetry recovers affine parallelism.
4. **`ideal_element`:** Algebraic intersection of lines and conics eliminates secant/tangent/complex case splits without geometric limits.
