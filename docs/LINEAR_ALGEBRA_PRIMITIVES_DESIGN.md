---
uri: realizations.docs/linear-algebra-primitives-design
title: "Concrete Algebraic Primitives: Matrix Calculus, PGL₃(F), Sharp Frame Transitivity & General Von Staudt Polarities"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: proposed
updated: 2026-12-23
tags:
  - literate-design
  - linear-algebra
  - mat3
  - pgl3
  - frame-transitivity
  - polarity
  - semple-kneebone
  - klein-erlangen
  - plain-data-law
  - constructivity
---

# Concrete Algebraic Primitives: Matrix Calculus, $\mathrm{PGL}_3(F)$, Sharp Frame Transitivity & General Von Staudt Polarities

> *"Projective geometry is a subject that lends itself naturally to algebraic treatment, and we have had no hesitation in developing it in this way—both because to do so affords a simple means of giving mathematical precision to intuitive geometrical concepts and arguments, and also because the extent to which algebra is now used in almost all branches of mathematics makes it reasonable to assume that the reader already possesses a working knowledge of its methods. We have accordingly taken for granted acquaintance with the elements of linear algebra and the calculus of matrices..."*  
> — **J. G. Semple & G. T. Kneebone**, *Algebraic Projective Geometry*, Preface (Oxford University Press, 1952)

> *"Nothing, in our opinion, could be more undesirable than that this traditionally elegant subject should be allowed to take on the appearance of being merely a dressing-room in which algebra is decked out in geometrical phraseology. We have, therefore, tried to show that although the basis of the formal structure is algebraic, the structure itself is thoroughgoing geometry, inasmuch as its concepts, its methods, and its results are all essentially dependent on geometrical ideas."*  
> — **J. G. Semple & G. T. Kneebone**, *Algebraic Projective Geometry*, Preface (1952)

This Phosphene literate design document specifies **Path 1 of our Dual-Path Architecture**: formalizing **concrete linear-algebraic primitives** (`Mat3 F`, `det`, `adjugate`, `GL3 F`, $\mathrm{PGL}_3(F)$ collineations, **sharp 4-point frame transitivity**, and **general non-singular symmetric-matrix polarities & ovals**) strictly in pure Lean 4 `Init`, with **`module` from day one**, **`0 Classical.choice`**, **`0 noncomputable`** in `Realizations/`, small flat lemmas (zero `if ... else if ... else` ladders), and full 6-kernel independent replay. It also records **Path 2 (The Synthetic Geometry Spine)** as our paired next horizon.

---

## Hot Lookup Table

| Architectural Concept | Intellectual / Mathematical Genealogy | Target Module | Primary Invariant |
| :--- | :--- | :--- | :--- |
| Plain-Data $3 \times 3$ Matrix Calculus (`Mat3 F`) | Semple & Kneebone Preface; Descartes's label systems; Plain-Data Law | `Realizations/Mat3.lean` | Flat 9-scalar `Type`, `0 Prop`, `0 noncomputable`, executable on `F2`/`F3`/`F5`/`ℚ`, depth `2/3` |
| Duality Adjointness & Cramer–Adjugate Laws | Grassmann $\Lambda^3 V$; $\langle Ap, l\rangle = \langle p, A^T l\rangle$; $A \operatorname{adj}(A) = (\det A)I$ | `Proofs/LinearAlgebra/Mat3Laws.lean` | Private `exteriorBracket` proof of `det_mul` & `mul_adjugate` (zero 729-term expansion); public depth `4/5` |
| Projective Linear Group $\mathrm{PGL}_3(F)$ | Felix Klein's *Erlangen Program* (1872); contragredient line action $(A^{-1})^T$ | `Proofs/LinearAlgebra/GL3.lean` | Extrinsic `GL3 F`, computable inverse, `GL3.toCollineation : Collineation (homogeneousIncidence F) _`; public depth `4/5` |
| Sharp 4-Point Frame Transitivity | Semple & Kneebone Ch. II/III (Fundamental Theorem of Projective Frames) | `Proofs/LinearAlgebra/FrameTransitivity.lean` | Explicit $A \in \mathrm{GL}_3(F)$ mapping $(e_1,e_2,e_3,u) \mapsto (p_1,p_2,p_3,p_4)$ + scalar uniqueness; public depth `5/5` |
| General Conic Polarities & Oval Theorem | Von Staudt–Reye polarity; $S = S^T, \det S \ne 0 \implies$ `Polarity` & `IsOvalConic` | `Proofs/LinearAlgebra/SymPolarity.lean` | Generalizes `unitPolarity` to *every* $p^T S p = 0$; invokes synthetic `polar_absolute_disjoint`; public depth `4/5` |
| Frozen Contract & Infinite/Finite DRT | AWS Cedar two-seam VGD; Phosphene 5-Tier Pyramid | `Verify/{Challenge,Solution,Comparator,Main}.lean` & `UnitTests/{Unit,Properties}/Mat3*` | Contract 19 (`ProjectiveLinearPrimitivesContract`), auto-discovered across all 6 kernels |

---

## 1. Intellectual Genealogy: Why Linear Algebra *Is* a Concrete Background Realization

In Chapter I of *Algebraic Projective Geometry*, Semple & Kneebone explain that a mathematical formalism does not always need to ground itself in physical surveying; it is often grounded by *"a more concrete part of mathematics itself."* In modern mathematics, physics, and computer science, **3D linear algebra and the calculus of $3 \times 3$ matrices** occupy that exact role: they are deeply internalized concrete primitives that simplify geometric reasoning dramatically when formalized cleanly.

### 1.1 Diagnosing What We Actually Built vs. What Kneebone Assumed

Up through `ADR-013`, `Proofs/Projective/` proved `IsProjectivePlane`, two-sided `Fano`, universal `Desargues`, universal `Pappus`, and `unitPolarity` using ad-hoc scalar coordinate helpers (`scalePoint`, `addPoints`, `exteriorBracket`, `grassmann_contraction`, `grassmann_plucker_syzygy`, `line_coord_of_collinear`, and a single hardcoded diagonal `unitForm`). Because we never built explicit matrix-calculus primitives:

1. **No Projective Transformation Group ($\mathrm{PGL}_3(F)$):** We defined synthetic `Collineation I J` in `Theory/Polarity.lean` (`ADR-011`), yet up through `ADR-013` we have only used `Collineation` for carrier-unpacking transfers (`rationalCollineation`, `moultonCollineation`)—never a single genuine geometric symmetry moving points and lines across $\mathbb{P}^2(F)$!
2. **No Reference-Frame Normalization (4-Point Transitivity):** In Semple & Kneebone Chapters II–III, the single greatest simplification of algebraic projective geometry is **projective frame transitivity**: *any* complete quadrangle $(p_1, p_2, p_3, p_4)$ can be carried onto the standard reference frame $(e_1, e_2, e_3, u)$ by an explicit invertible $3 \times 3$ matrix $A \in \mathrm{GL}_3(F)$, unique up to non-zero scalar scaling. Without `GL3` and frame transitivity, every coordinate theorem must be proved against an arbitrary frame from scratch.
3. **Hardcoded Diagonal Conic Only:** Our polarity bridge (`Proofs/Projective/UnitPolarity.lean`) only knows the single diagonal equation $x^2 + y^2 - z^2 = 0$. In Semple & Kneebone, *every* non-singular symmetric $3 \times 3$ matrix $S = S^T$ ($\det S \ne 0$) defines a von Staudt polarity $p \mapsto S p$ and a projective conic $p^T S p = 0$ (including $xz - y^2 = 0$, $yz + zx + xy = 0$, etc.), all unified by one theorem.
4. **Fragmented Cramer/Grassmann Identities:** Our `grassmann_contraction` and `grassmann_plucker_syzygy` are secretly projections of one classical matrix law:
   $$A \cdot \operatorname{adj}(A) \;=\; \operatorname{adj}(A) \cdot A \;=\; (\det A) \cdot I.$$

### 1.2 Why Formalizing Linear Algebra *Prevents* Kneebone's "Dressing-Room"

The "dressing-room" failure mode is unstructured scalar coordinate bashing wearing geometric names. By factoring **reusable matrix calculus** cleanly into `Realizations/Mat3.lean` + `Proofs/LinearAlgebra/`, two things happen simultaneously:
- The **algebraic base** becomes clean, general, executable, and testable across `F2`, `F3`, `F5`, and `ℚ`.
- Every high-level linear-algebraic bridge lands directly on a **synthetic geometric interface** in `Theory/`:
  $$\mathrm{GL}_3(F) \longrightarrow \mathrm{Collineation}\;(\mathbb{P}^2(F)), \qquad \mathrm{SymGL}_3(F) \longrightarrow \mathrm{Polarity}\;(\mathbb{P}^2(F)).$$

---

## 2. Formalisms (Mathematical & Type-Theoretic Specification)

### 2.1 Plain-Data $3 \times 3$ Matrix Calculus (`Realizations/Mat3.lean`)

Adhering strictly to the **Plain-Data Law** (`0 Prop` fields, `0 noncomputable`, `deriving DecidableEq, Repr, Inhabited`) and **Hickey–Tellman naming** (never conflating a matrix row with a `PointCoordinates` locus):

```lean
structure Mat3 (F : Type) where
  a11 : F; a12 : F; a13 : F
  a21 : F; a22 : F; a23 : F
  a31 : F; a32 : F; a33 : F
  deriving DecidableEq, Repr, Inhabited
```

Over any `[ComputableField F]` (finite or infinite—including `F2`, `F3`, `F5`, `Rational`), `Realizations.Mat3` provides total, computable operations:
- **Constructors & Projections:** `Mat3.id`, `Mat3.diag (d₁ d₂ d₃ : F)`, `Mat3.fromColumns (u v w : PointCoordinates F)`, `Mat3.col1 / col2 / col3 : Mat3 F → PointCoordinates F`, `Mat3.fromRows (l m n : LineCoordinates F)`.
- **Matrix Algebra:** `Mat3.mul`, `Mat3.transpose`, `Mat3.scaleMat (s : F) (A : Mat3 F)`.
- **Point & Line Actions:**
  - Covariant point action `A.mulPoint p`:
    $$(A p)_i = \sum_{j=1}^3 a_{ij} p_j.$$
  - Covariant line action `A.mulLine l` (so the contragredient action on dual coordinates is `(A⁻¹)ᵀ.mulLine l`, or scaling-equivalently `(adj A)ᵀ.mulLine l`!):
    $$(A l)_i = \sum_{j=1}^3 a_{ij} l_j.$$
- **Determinant, Adjugate & Quadratic Form:**
  - `Mat3.det A`: standard cofactor expansion along row 1 (or column-triple determinant):
    $$\det(A) = a_{11}(a_{22}a_{33} - a_{23}a_{32}) - a_{12}(a_{21}a_{33} - a_{23}a_{31}) + a_{13}(a_{21}a_{32} - a_{22}a_{31}).$$
  - `Mat3.adjugate A`: exact cofactor transpose whose rows are the three cross-products `join A.col2 A.col3`, `join A.col3 A.col1`, `join A.col1 A.col2`!
  - `Mat3.quadraticForm (S : Mat3 F) (p : PointCoordinates F) : F`:
    $$Q_S(p) = p^T S p = \langle p,\, \mathrm{dualPoint}(S \cdot p)\rangle.$$
  - `Mat3.conicBool (S : Mat3 F) (p : PointCoordinates F) : Bool := (quadraticForm S p == 0)`.

---

### 2.2 Constructive Matrix Laws Without Polynomial Explosion (`Proofs/LinearAlgebra/Mat3Laws.lean`)

A classic trap in pure-`Init` Lean 4 (without `ring` / Mathlib) is proving $\det(AB) = \det(A)\det(B)$ by brute-force expansion of $729$ monomials. Instead, we exploit our existing constructive exterior algebra (`Proofs.Projective.Exterior`, imported **privately** inside `module Proofs.LinearAlgebra.Mat3Laws`!):

1. **Duality Adjointness Law (the single most important identity in projective linear algebra):**
   $$\forall A \in M_3(F),\; p \in F^3,\; l \in (F^3)^*, \qquad \langle A p,\; l \rangle \;=\; \langle p,\; A^T l \rangle.$$
   *(Proof: 6 lines of distributivity and `ac_rfl`.)*
2. **Column-Determinant Bridge:**
   $$\det(A) \;=\; [A_{\cdot 1},\; A_{\cdot 2},\; A_{\cdot 3}] \qquad (\texttt{exteriorBracket A.col1 A.col2 A.col3}).$$
3. **Adjugate Identities (6-Line Exterior Proof!):**
   Because the three rows of $\operatorname{adj}(A)$ are literally $A_{\cdot 2} \wedge A_{\cdot 3}$, $A_{\cdot 3} \wedge A_{\cdot 1}$, and $A_{\cdot 1} \wedge A_{\cdot 2}$, the $(i, j)$ entry of $\operatorname{adj}(A) \cdot A$ is $[A_{\cdot j_1}, A_{\cdot j_2}, A_{\cdot j}]$—which equals $\det(A)$ on the diagonal ($i = j$) and $0$ off the diagonal ($i \ne j$) by `exteriorBracket_self*`!
   $$\operatorname{adj}(A) \cdot A \;=\; (\det A) \cdot I.$$
   Taking transposes (using $\operatorname{adj}(A^T) = \operatorname{adj}(A)^T$ and $\det(A^T) = \det(A)$) yields the right-sided identity in 3 lines:
   $$A \cdot \operatorname{adj}(A) \;=\; (\det A) \cdot I.$$
4. **Multiplicativity of Determinant via Trilinearity of $\Lambda^3 V$:**
   Each column of $AB$ is a linear combination of the three columns of $A$:
   $$(AB)_{\cdot j} = b_{1j} A_{\cdot 1} + b_{2j} A_{\cdot 2} + b_{3j} A_{\cdot 3}.$$
   Expanding $[(AB)_{\cdot 1}, (AB)_{\cdot 2}, (AB)_{\cdot 3}]$ via `exteriorBracket_add_*`, `exteriorBracket_scale_*`, and alternating cancellation (`exteriorBracket_self*`, `exteriorBracket_swap12`) immediately factors out $[A_{\cdot 1}, A_{\cdot 2}, A_{\cdot 3}] = \det(A)$, leaving:
   $$\det(AB) \;=\; \det(A) \cdot \det(B).$$

---

### 2.3 The Projective General Linear Group $\mathrm{PGL}_3(F)$ (`Proofs/LinearAlgebra/GL3.lean`)

Define the extrinsic invertible-matrix group over any `[ComputableField F] [LawfulField F]`:

$$\mathrm{GL}_3(F) \triangleq \{ A : \mathrm{Mat3}\; F \mid \det(A) \neq 0 \}.$$

- **Computable Inverse (`0 Classical.choice`):**
  $$A^{-1} \triangleq (\det A)^{-1} \cdot \operatorname{adj}(A), \qquad A \cdot A^{-1} = I,\quad A^{-1} \cdot A = I.$$
- **Non-Degeneracy Preservation:** For $A \in \mathrm{GL}_3(F)$ and $p \ne 0$, $A p \ne 0$ (since $A^{-1}(A p) = p \ne 0$).
- **Synthetic Projective Action (`GL3.toCollineation`):**
  For every $A \in \mathrm{GL}_3(F)$, construct an explicit synthetic collineation
  $$\Phi_A : \mathrm{Collineation}\;(\mathrm{homogeneousIncidence}\; F)\;(\mathrm{homogeneousIncidence}\; F)$$
  with:
  - `toPoint p := canonicalPoint (A.val.mulPoint p.val) _`
  - `toLine l := canonicalLine (A.inv.val.transpose.mulLine l.val) _`
  - `invPoint := toPoint A.inv`, `invLine := toLine A.inv`
  - **Incidence Preservation (`map_incident_iff`):** 3 lines directly from **Duality Adjointness**:
    $$\langle A p,\; (A^{-1})^T l \rangle \;=\; \langle A^{-1}(A p),\; l \rangle \;=\; \langle p,\; l \rangle.$$
- **Group Action Laws:** $\Phi_I = \mathrm{id}$, $\Phi_{AB} = \Phi_A \circ \Phi_B$, and $\Phi_{s A} = \Phi_A$ for every $s \ne 0$ (the projective kernel of $\mathrm{GL}_3(F) \twoheadrightarrow \mathrm{PGL}_3(F)$ is precisely the scalar matrices $F^\times \cdot I$!).

---

### 2.4 Sharp 4-Point Frame Transitivity (`Proofs/LinearAlgebra/FrameTransitivity.lean`)

Let the **standard projective reference frame** in $\mathbb{P}^2(F)$ be:
$$e_1 = [1:0:0], \quad e_2 = [0:1:0], \quad e_3 = [0:0:1], \quad u = [1:1:1].$$

1. **Existence (Constructive, Zero Choice):**
   Given **any** complete quadrangle `IsCompleteQuadrangle (homogeneousIncidence F) p₁ p₂ p₃ p₄`:
   - By `grassmann_plucker_syzygy`, the four exterior brackets $\Delta = [p_1, p_2, p_3]$, $\alpha = [p_4, p_2, p_3]$, $\beta = [p_1, p_4, p_3]$, $\gamma = [p_1, p_2, p_4]$ are all non-zero and satisfy:
     $$\Delta \cdot p_4 = \alpha \cdot p_1 + \beta \cdot p_2 + \gamma \cdot p_3.$$
   - Form $A \triangleq \mathrm{fromColumns}\;(\alpha \cdot p_1)\;(\beta \cdot p_2)\;(\gamma \cdot p_3)$.
   - Then $\det(A) = \alpha \beta \gamma \Delta \neq 0$, so $A \in \mathrm{GL}_3(F)$, and $\Phi_A$ maps $(e_1, e_2, e_3, u) \mapsto (p_1, p_2, p_3, p_4)$!
2. **Sharpness (Uniqueness up to Non-Zero Scalar):**
   If $A \in \mathrm{GL}_3(F)$ satisfies $\Phi_A(e_i) = e_i$ ($i = 1, 2, 3$) and $\Phi_A(u) = u$:
   - Fixing $e_1, e_2, e_3$ forces $A = \mathrm{diag}(d_1, d_2, d_3)$ with $d_i \neq 0$.
   - Fixing $u = [1:1:1]$ forces $(d_1, d_2, d_3) = s \cdot (1, 1, 1)$, hence $A = s \cdot I$ for some $s \ne 0$!
3. **Full Transitivity Corollary:**
   For *any two* ordered complete quadrangles $(p_1,p_2,p_3,p_4)$ and $(q_1,q_2,q_3,q_4)$ in $\mathbb{P}^2(F)$, there exists $M = A_q A_p^{-1} \in \mathrm{GL}_3(F)$ whose collineation maps $p_i \mapsto q_i$ ($i = 1,2,3,4$), and any two such matrices differ by a non-zero scalar multiple.

---

### 2.5 General Symmetric-Matrix Polarities & Universal Oval Conics (`Proofs/LinearAlgebra/SymPolarity.lean`)

Define the extrinsic carrier of non-singular symmetric bilinear forms over any `[ComputableField F] [LawfulField F]`:

$$\mathrm{SymGL}_3(F) \triangleq \{ S : \mathrm{Mat3}\; F \mid S^T = S \;\land\; \det(S) \neq 0 \}.$$

1. **General Von Staudt Polarity Construction (`SymGL3.toPolarity`):**
   - `polar p := canonicalLine (dualPoint (S.val.mulPoint p.val)) _`
   - `pole l := canonicalPoint (S.inv.val.mulPoint (dualLine l.val)) _`
   - **La Hire Reciprocity:** Directly from **Duality Adjointness** + symmetry $S^T = S$:
     $$\langle p,\, S q\rangle = \langle S^T p,\, q\rangle = \langle S p,\, q\rangle = \langle q,\, S p\rangle!$$
   - **Absolute-Locus Bridge:**
     $$(S.\mathrm{toPolarity}).\mathrm{isAbsolutePoint}\; p \;\iff\; \mathrm{Mat3.conicBool}\; S.\mathrm{val}\; p.\mathrm{val} = \mathrm{true}.$$
2. **Universal General Oval Theorem (`char ≠ 2`):**
   For **EVERY** `[LawfulField F]` with `1 + 1 ≠ 0` and **EVERY** $S \in \mathrm{SymGL}_3(F)$:
   $$(S.\mathrm{toPolarity}).\mathrm{IsOvalConic}.$$
   *Proof:* Expand the bilinear form $B_S(\alpha a - \beta b, \alpha a - \beta b) = \alpha^2 B_S(a,a) - (1+1)\alpha\beta B_S(a,b) + \beta^2 B_S(b,b) = 0$ on any collinear triple $(a, b, c)$ of absolute points, cancel $(1+1)\alpha\beta \ne 0$ to obtain $B_S(a, b) = 0$ (conjugacy), and invoke our **synthetic** `Proofs.Polarity.polar_absolute_disjoint` for an immediate contradiction!
3. **Concrete Instantiations:**
   - `unitConicMatrix := Mat3.diag 1 1 (-1)` recovers $x^2 + y^2 - z^2 = 0$.
   - `circumConicMatrix` ($yz + zx + xy = 0$ with $S = \begin{pmatrix}0&1&1\\1&0&1\\1&1&0\end{pmatrix}$, $\det S = 2 \ne 0$ in $\operatorname{char} \ne 2$) gives a non-diagonal conic passing through $e_1, e_2, e_3$!

---

## 3. Design Thinking: Rejected Alternatives & Trade-Offs

| Alternative | Why It Is Tempting | Why We Reject It (Standard Violated) |
| :--- | :--- | :--- |
| **1. `Fin 3 → Fin 3 → F` function-based matrices** (Mathlib `Matrix` style) | Polymorphic in dimension $n$. | **Hurts Plain-Data Law & Executability:** loses `deriving DecidableEq, Repr, Inhabited` without custom boilerplate, slows `decide` / `Plausible`, and requires `Fin` index arithmetic (`Finset.sum`) that does not exist in pure `Init`. |
| **2. Storing 3 `PointCoordinates F` rows inside `Mat3`** | Reuses `PointCoordinates` accessors. | **Violates Hickey–Tellman naming:** matrix rows act as covectors (or coordinate components), not projective point loci; a flat 9-scalar `structure Mat3` with explicit `fromColumns`/`fromRows` keeps roles unambiguous. |
| **3. Proving `det_mul` by brute-force 729-term expansion** | Conceptually naive, no exterior algebra needed. | **Violates Cold-Read Law & Lean elaboration budgets:** slow, unreadable, and ignores our existing alternating trilinear `exteriorBracket`. |
| **4. Chosen Design:** Flat plain-data `Mat3 F`, private `exteriorBracket` proof of Cramer & `det_mul`, extrinsic `GL3` / `SymGL3` landing directly on `Theory.Polarity.{Collineation, Polarity}` | Executable across `F2`/`F3`/`F5`/`ℚ`, `0 Classical.choice`, public DAG depth `≤ 5/5`, small flat lemmas, zero `else if`. | Fixed to $3 \times 3$ (plane projective geometry $\mathbb{P}^2$)—appropriate by **Returnability-Before-Generality** until $\mathbb{P}^3$ is needed. |

---

## 4. Trust Harness, Contract 19 & DFT Plan

1. **Frozen Contract 19 (`ProjectiveLinearPrimitivesContract` in `Verify/Challenge.lean`):**
   Stated purely in `Theory/` + `Realizations/` (zero `Proofs/` imports), asserting on `F3`, `F5`, and `ℚ` (via `homogeneousIncidence` / `rationalIncidence`):
   - **4-Point Frame Transitivity:** For every complete quadrangle $(p_1, p_2, p_3, p_4)$ in $\mathbb{P}^2(\mathbb{F}_3)$ and $\mathbb{P}^2(\mathbb{F}_5)$ (and via `GL3` parametrically over every `[LawfulField F]`), there exists a synthetic `Collineation` carrying the standard frame $(e_1, e_2, e_3, u)$ onto $(p_1, p_2, p_3, p_4)$.
   - **General Non-Diagonal Conic Polarity & Oval:** The non-diagonal circumconic $yz + zx + xy = 0$ (`circumConicMatrix`) is realized as a synthetic `Polarity` satisfying `IsOvalConic` in $\mathbb{P}^2(\mathbb{F}_3)$ and $\mathbb{P}^2(\mathbb{F}_5)$ (and $\mathbb{P}^2(\mathbb{Q})$!).
   - Automatically discovered by `lake exe RealizationsMultiKernel` (`18 → 19` contracts, `16 → 17` comparator `Prop` bindings) across all **6 independent kernels**.
2. **Tier 2 & Tier 3 DFT Suites (`UnitTests/`):**
   - `UnitTests/Unit/Mat3.lean`: `#guard` and unit checks on `F2`, `F3`, `F5`, and `Rational` for `mul`, `transpose`, `det`, `adjugate`, `mul_adjugate = det • id`, contragredient incidence preservation, and circumconic $yz + zx + xy = 0$ points.
   - `UnitTests/Properties/Mat3Props.lean`: `Plausible` property tests over `F2`, `F3`, `F5`, and bounded `Rational` verifying `det (A * B) = det A * det B`, `A * adj A = det A • I`, duality adjointness $\langle Ap, l\rangle = \langle p, A^T l\rangle$, and active falsification showing singular matrices ($\det A = 0$) collapse non-zero vectors to `0` (motivating extrinsic `GL3`).

---

## 5. Paired Next Horizon (Ticketed Path 2 — The Synthetic Geometry Spine)

Holding Semple & Kneebone's dual ethos cleanly in view, immediately following Path 1 we ticket **Path 2 (Purely Synthetic Projective Geometry in `Theory/` + `Proofs/`, zero coordinates)**:
1. **Converse of Desargues (`DesarguesAxiom I → DualDesarguesAxiom I`):** Purely synthetic proof that Desargues is self-dual (immediately yielding `¬ DualDesarguesAxiom moultonIncidence`).
2. **Synthetic Polarity Geometry (`Proofs/Polarity.lean` extension):** Pole of a chord = meet of its two tangents; self-polar triangles and their duality.
3. **Von Staudt's Harmonic Conjugates (`Theory/Harmonic.lean`):** Quadrangular `IsHarmonic I a b c d`, **Fano ↔ harmonic separation**, and **Desargues → uniqueness of the fourth harmonic point**.
4. **Hessenberg's Theorem (`PappusAxiom I → DesarguesAxiom I`):** Purely synthetic proof uniting our two configuration axioms (immediately yielding `¬ PappusAxiom moultonIncidence`).

---

## 6. Pre-Flight Standards Rehearsal

| Standard / Ethos | Pre-Flight Check for Path 1 (`Mat3` / `GL3` / `FrameTransitivity` / `SymPolarity`) |
| :--- | :--- |
| **`module` From Day One** | Every new file (`Realizations/Mat3.lean`, `Proofs/LinearAlgebra/*.lean`) starts with `module`, strict minimal `public import`s, private proof helpers (`import Proofs.Projective.Exterior`, `import Proofs.Algebra.FieldLemmas`). |
| **Decomposition Ethos** | Small single-purpose lemmas (~5–25 lines), shallow nesting, **zero `if ... else if ... else` ladders**, vertical breathing room well under the `≤ 350`-line anti-monolith guardrail. |
| **Plain-Data Law** | `Realizations/Mat3.lean` has zero `Prop` fields, zero proofs/tactics, `0 noncomputable`, `deriving DecidableEq, Repr, Inhabited`. |
| **Zero-Magic Law** | Zero new typeclasses (`GL3`, `SymGL3` are explicit extrinsic subtypes); zero new global `@[simp]` pollution. |
| **2D Modularity Ceilings** | `Realizations/Mat3.lean` depth `2/3`; `Proofs/LinearAlgebra/{Mat3Laws,GL3,SymPolarity}` public depth `4/5`, `FrameTransitivity` public depth `5/5`; total depth `≤ 8/10`; zero internal barrel imports. |
| **Strict Constructivity & 6-Kernel Replay** | `0 Classical.choice` (`[propext, Quot.sound]`), `0 sorryAx`, auto-discovered as Contract 19 across all 6 independent kernels. |
