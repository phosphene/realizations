---
uri: realizations.docs/linear-algebra-primitives-design
title: "Concrete Algebraic Primitives: LinearTransform3, InvertibleTransform3, Sharp Frame Transitivity & PolarityForm3"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: proposed
updated: 2026-12-23
tags:
  - literate-design
  - linear-algebra
  - linear-transform3
  - bilinear-form3
  - frame-transitivity
  - polarity
  - frege-tellman
  - semple-kneebone
  - klein-erlangen
  - plain-data-law
  - constructivity
---

# Concrete Algebraic Primitives: `LinearTransform3`, `InvertibleTransform3`, Sharp Frame Transitivity & `PolarityForm3`

> *"Projective geometry is a subject that lends itself naturally to algebraic treatment, and we have had no hesitation in developing it in this way—both because to do so affords a simple means of giving mathematical precision to intuitive geometrical concepts and arguments, and also because the extent to which algebra is now used in almost all branches of mathematics makes it reasonable to assume that the reader already possesses a working knowledge of its methods. We have accordingly taken for granted acquaintance with the elements of linear algebra and the calculus of matrices..."*  
> — **J. G. Semple & G. T. Kneebone**, *Algebraic Projective Geometry*, Preface (Oxford University Press, 1952)

> *"Nothing, in our opinion, could be more undesirable than that this traditionally elegant subject should be allowed to take on the appearance of being merely a dressing-room in which algebra is decked out in geometrical phraseology. We have, therefore, tried to show that although the basis of the formal structure is algebraic, the structure itself is thoroughgoing geometry, inasmuch as its concepts, its methods, and its results are all essentially dependent on geometrical ideas."*  
> — **J. G. Semple & G. T. Kneebone**, *Algebraic Projective Geometry*, Preface (1952)

This Phosphene literate design document specifies **Path 1 of our Dual-Path Architecture**: formalizing **concrete linear-algebraic primitives** under **Frege–Tellman naming and type-boundary discipline** (`LinearTransform3`, `BilinearForm3`, `InvertibleTransform3`, `ReferenceFrame3`, and `PolarityForm3`) strictly in pure Lean 4 `Init`, with **`module` from day one**, **`0 Classical.choice`**, **`0 noncomputable`** in `Realizations/`, small flat lemmas (zero `if ... else if ... else` ladders), and full 6-kernel independent replay. It also tickets **Path 2 (The Synthetic Geometry Spine)** as our paired next horizon.

---

## Hot Lookup Table: The Frege–Tellman Naming Stack

| Layer | Type / Module Name | Mathematical Role & Fregean *Sinn* (with NL Gloss) | Primary Invariant |
| :--- | :--- | :--- | :--- |
| **1. Core Primitive** | `LinearTransform3 F` (`Realizations/LinearTransform3.lean`) | Plain-data linear endomorphism $F^3 \to F^3$ (transforms by similarity $PAP^{-1}$; acts on points via `applyToPoint` and pulls lines back via `pullbackLine`). | Flat 9-scalar `Type`, `0 Prop`, `0 noncomputable`, executable on `F2`/`F3`/`F5`/`ℚ`, depth `2/3` |
| **2. Bilinear Pairing** | `BilinearForm3 F` (`Realizations/BilinearForm3.lean`) | Plain-data wrapper around `LinearTransform3 F` representing a pairing $F^3 \times F^3 \to F$ (transforms by congruence $P^T S P$; exposes `evaluate`, `quadraticValue`, `isOnConic`). | Zero-cost wrapper preventing bilinear forms from being composed as collineations; depth `3/3` |
| **3. Algebraic Laws** | `Proofs/LinearAlgebra/LinearTransform3Laws.lean` | Core identities proved once via private exterior algebra: duality adjointness $\langle T(p), l\rangle = \langle p, T^*(l)\rangle$, $T \circ \operatorname{adj}(T) = (\det T)\cdot I$, and $\det(T \circ U) = \det(T)\det(U)$. | Zero 729-term polynomial expansion; public depth `4/5` |
| **4. Invertible Group** | `InvertibleTransform3 F` (`Proofs/LinearAlgebra/InvertibleTransform3.lean`) | Extrinsic subtype of `LinearTransform3 F` with `determinant ≠ 0`, computable `inverse`, group laws, and `toCollineation : Collineation (homogeneousIncidence F) _`. | Realizes $\mathrm{PGL}_3(F)$ via Klein's Erlangen action; public depth `4/5` |
| **5. Frame Transitivity** | `ReferenceFrame3 F` (`Proofs/LinearAlgebra/FrameTransitivity.lean`) | Constructive lift from any complete quadrangle $(p_1, p_2, p_3, p_4)$ to an `InvertibleTransform3 F` carrying the standard frame $(e_1, e_2, e_3, u)$ onto it, unique up to scalar scaling. | Semple & Kneebone Ch. II/III sharp 4-point transitivity; public depth `5/5` |
| **6. Conic Polarities** | `PolarityForm3 F` (`Proofs/LinearAlgebra/PolarityForm3.lean`) | Extrinsic subtype of `BilinearForm3 F` with `transpose = self` and `determinant ≠ 0`, mapping to a synthetic `Polarity` and proving `IsOvalConic` whenever `1 + 1 ≠ 0`. | Generalizes `unitPolarity` to *every* non-singular projective conic; public depth `4/5` |
| **7. Frozen Contract & DRT** | `Verify/Challenge.lean` & `UnitTests/{Unit,Properties}/LinearTransform3*` | Contract 19 (`ProjectiveLinearPrimitivesContract`) + finite/bounded-rational `Plausible` + singular-transform falsification. | Zero `Proofs` in `Challenge`; auto-discovered across all 6 kernels |

---

## 1. Intellectual Genealogy: Why Linear Algebra *Is* a Concrete Background Realization

In Chapter I of *Algebraic Projective Geometry*, Semple & Kneebone explain that a mathematical formalism does not always need to ground itself in physical surveying; it is often grounded by *"a more concrete part of mathematics itself."* In modern mathematics, physics, and computer science, **3D linear algebra and the calculus of $3 \times 3$ linear maps and bilinear forms** occupy that exact role: they are deeply internalized concrete primitives that simplify geometric reasoning dramatically when formalized cleanly.

### 1.1 Diagnosing What We Actually Built vs. What Kneebone Assumed

Up through `ADR-013`, `Proofs/Projective/` proved `IsProjectivePlane`, two-sided `Fano`, universal `Desargues`, universal `Pappus`, and `unitPolarity` using ad-hoc scalar coordinate helpers (`scalePoint`, `addPoints`, `exteriorBracket`, `grassmann_contraction`, `grassmann_plucker_syzygy`, `line_coord_of_collinear`, and a single hardcoded diagonal `unitForm`). Because we never built explicit linear-algebraic primitives:

1. **No Projective Transformation Group ($\mathrm{PGL}_3(F)$):** We defined synthetic `Collineation I J` in `Theory/Polarity.lean` (`ADR-011`), yet up through `ADR-013` we have only used `Collineation` for carrier-unpacking transfers (`rationalCollineation`, `moultonCollineation`)—never a single genuine geometric symmetry moving points and lines across $\mathbb{P}^2(F)$!
2. **No Reference-Frame Normalization (4-Point Transitivity):** In Semple & Kneebone Chapters II–III, the single greatest simplification of algebraic projective geometry is **projective frame transitivity**: *any* complete quadrangle $(p_1, p_2, p_3, p_4)$ can be carried onto the standard reference frame $(e_1, e_2, e_3, u)$ by an explicit invertible linear transform, unique up to non-zero scalar scaling. Without `InvertibleTransform3` and `ReferenceFrame3`, every coordinate theorem must be proved against an arbitrary frame from scratch.
3. **Hardcoded Diagonal Conic Only:** Our polarity bridge (`Proofs/Projective/UnitPolarity.lean`) only knows the single diagonal equation $x^2 + y^2 - z^2 = 0$. In Semple & Kneebone, *every* non-singular symmetric bilinear form $B(p, q) = p^T S q$ ($S^T = S, \det S \ne 0$) defines a von Staudt polarity and a projective conic $B(p, p) = 0$ (including $xz - y^2 = 0$, $yz + zx + xy = 0$, etc.), all unified by one theorem.
4. **Fragmented Cramer/Grassmann Identities:** Our `grassmann_contraction` and `grassmann_plucker_syzygy` are secretly projections of one classical identity:
   $$T \circ \operatorname{adj}(T) \;=\; \operatorname{adj}(T) \circ T \;=\; (\det T) \cdot I.$$

### 1.2 Frege & Zach Tellman Naming Discipline (Why Not `Mat3` / `GL3` / `SymGL3`)

Naming the primitive layer `Mat3` / `GL3` / `SymGL3` would violate our Hickey–Tellman naming standard (`ADR-009`) for three precise reasons:

1. **Frege's *Sinn* vs. *Bedeutung* (Sense vs. Reference):** Nine scalars in a $3 \times 3$ array are the *reference* (the underlying storage container). In projective geometry, that exact same reference carries at least three incompatible *senses* (modes of presentation):
   - A **linear endomorphism** $V \to V$ sending points to points (transforms under change of basis by **similarity** $P A P^{-1}$): **`LinearTransform3 F`**.
   - A **bilinear / quadratic form** $V \times V \to F$ or correlation $V \to V^*$ sending points to lines (transforms by **congruence** $P^T S P$): **`BilinearForm3 F`**.
   - A **coordinate reference frame** packaging basis points and a unit point to define coordinates: **`ReferenceFrame3 F`**.
   Calling all three `Mat3` collapses distinct mathematical senses into one undifferentiated storage container.
2. **Tellman's Narrow vs. Broad Naming (*Elements of Clojure*):** Broad, terse abbreviations (`Mat3`, `GL3`, `SymGL3`) force the reader to reconstruct mathematical intent from surrounding code. Narrow, role-specific names (`LinearTransform3`, `InvertibleTransform3`, `BilinearForm3`, `PolarityForm3`, `ReferenceFrame3`) make invalid operations—such as composing two bilinear forms as if they were point-to-point collineations—visibly awkward even before the typechecker rejects them.
3. **Frege's Saturated vs. Unsaturated:** A `PointCoordinates F` is a saturated object (a concrete triple). A `LinearTransform3 F` or `BilinearForm3 F` is an unsaturated function waiting to act on coordinates. Natural-language method names (`T.applyToPoint p`, `T.pullbackLine l`, `B.evaluate p q`, `B.quadraticValue p`, `B.isOnConic p`) keep geometric intent readable at every call site, while a uniform trailing `3` gives the entire stack a clean, consistent rhythm.

---

## 2. Formalisms (Mathematical & Type-Theoretic Specification)

### 2.1 Plain-Data `LinearTransform3 F` (`Realizations/LinearTransform3.lean`, depth `2/3`)

Adhering strictly to the **Plain-Data Law** (`0 Prop` fields, `0 noncomputable`, `deriving DecidableEq, Repr, Inhabited`):

```lean
structure LinearTransform3 (F : Type) where
  a11 : F; a12 : F; a13 : F
  a21 : F; a22 : F; a23 : F
  a31 : F; a32 : F; a33 : F
  deriving DecidableEq, Repr, Inhabited
```

Over any `[ComputableField F]` (finite or infinite—`F2`, `F3`, `F5`, `Rational`), `LinearTransform3` owns the single computational engine:
- **Constructors & Projections:** `identity`, `diagonal (d₁ d₂ d₃ : F)`, `fromColumns (u v w : PointCoordinates F)`, `fromRows (l m n : LineCoordinates F)`, `col1 / col2 / col3 : LinearTransform3 F → PointCoordinates F`.
- **Algebraic Operations:** `compose`, `transpose`, `scale (s : F) (T : LinearTransform3 F)`.
- **Geometric Actions:**
  - `applyToPoint (T : LinearTransform3 F) (p : PointCoordinates F) : PointCoordinates F` (covariant pushforward $p \mapsto T p$):
    $$(T p)_i = \sum_{j=1}^3 a_{ij} p_j.$$
  - `pullbackLine (T : LinearTransform3 F) (l : LineCoordinates F) : LineCoordinates F` (contravariant pullback $l \mapsto T^T l$):
    $$(T^* l)_j = \sum_{i=1}^3 a_{ij} l_i.$$
- **Determinant & Adjugate:**
  - `determinant T`: $a_{11}(a_{22}a_{33} - a_{23}a_{32}) - a_{12}(a_{21}a_{33} - a_{23}a_{31}) + a_{13}(a_{21}a_{32} - a_{22}a_{31})$.
  - `adjugate T`: cofactor transpose whose three rows are literally the cross-products `join T.col2 T.col3`, `join T.col3 T.col1`, `join T.col1 T.col2`.

### 2.2 Plain-Data `BilinearForm3 F` (`Realizations/BilinearForm3.lean`, depth `3/3`)

Sharp Fregean separation at the Layer 1c API boundary via a zero-cost plain-data wrapper (`0 Prop`, `0 noncomputable`):

```lean
structure BilinearForm3 (F : Type) where
  underlying : LinearTransform3 F
  deriving DecidableEq, Repr, Inhabited
```

Exposing pairing-specific operations (never exposing `compose` or `applyToPoint` directly!):
- `polarCoordinates (B : BilinearForm3 F) (p : PointCoordinates F) : LineCoordinates F := dualPoint (B.underlying.applyToPoint p)`
- `evaluate (B : BilinearForm3 F) (p q : PointCoordinates F) : F` (computes $p^T S q$ via `p.x * (S q).x + p.y * (S q).y + p.z * (S q).z`)
- `quadraticValue (B : BilinearForm3 F) (p : PointCoordinates F) : F := B.evaluate p p`
- `isOnConic (B : BilinearForm3 F) (p : PointCoordinates F) : Bool := (B.quadraticValue p == 0)`
- Concrete canonical forms: `unitConicForm` ($\mathrm{diag}(1, 1, -1)$ for $x^2 + y^2 - z^2 = 0$) and `circumConicForm` ($\begin{pmatrix}0&1&1\\1&0&1\\1&1&0\end{pmatrix}$ for $yz + zx + xy = 0$).

---

### 2.3 Constructive Laws Without Polynomial Explosion (`Proofs/LinearAlgebra/LinearTransform3Laws.lean`)

Every algebraic law is proved **once** on `LinearTransform3 F`, importing `Proofs.Projective.Exterior` **privately** (keeping public DAG depth at `4/5`):

1. **Duality Adjointness Law** (*pushing a point forward matches pulling a line back*):
   $$\forall T, p, l, \qquad \langle T.\mathrm{applyToPoint}\; p,\; l \rangle \;=\; \langle p,\; T.\mathrm{pullbackLine}\; l \rangle.$$
2. **Column-Determinant Bridge:**
   $$T.\mathrm{determinant} \;=\; \mathrm{exteriorBracket}\; T.\mathrm{col1}\; T.\mathrm{col2}\; T.\mathrm{col3}.$$
3. **Adjugate Identities (6-Line Exterior Proof):**
   Because the three rows of `T.adjugate` are `join T.col2 T.col3`, `join T.col3 T.col1`, and `join T.col1 T.col2`, the entries of `T.adjugate.compose T` are `exteriorBracket` evaluations—giving `T.determinant` on the diagonal and `0` off-diagonal via `exteriorBracket_self*`:
   $$T.\mathrm{adjugate}.\mathrm{compose}\; T \;=\; T.\mathrm{scale}\; T.\mathrm{determinant}\; \mathrm{identity}.$$
   Taking transposes (`adjugate_transpose`, `determinant_transpose`) yields the right-sided identity in 3 lines:
   $$T.\mathrm{compose}\; T.\mathrm{adjugate} \;=\; \mathrm{scale}\; T.\mathrm{determinant}\; \mathrm{identity}.$$
4. **Multiplicativity of Determinant via Trilinearity of $\Lambda^3 V$:**
   Each column of `T.compose U` is a linear combination of `T`'s columns; expanding `exteriorBracket` by trilinearity and alternating cancellation factors out `T.determinant` directly:
   $$(T.\mathrm{compose}\; U).\mathrm{determinant} \;=\; T.\mathrm{determinant} \cdot U.\mathrm{determinant}.$$

---

### 2.4 `InvertibleTransform3 F` & Synthetic Collineations (`Proofs/LinearAlgebra/InvertibleTransform3.lean`)

Define the extrinsic invertible group over any `[ComputableField F] [LawfulField F]`:

$$\mathrm{InvertibleTransform3}\; F \;\triangleq\; \{ T : \mathrm{LinearTransform3}\; F \mid T.\mathrm{determinant} \neq 0 \}.$$

- **Computable Inverse (`0 Classical.choice`):**
  $$T^{-1} \triangleq \mathrm{scale}\; (T.\mathrm{determinant})^{-1}\; T.\mathrm{adjugate}, \qquad T \circ T^{-1} = I,\quad T^{-1} \circ T = I.$$
- **Synthetic Projective Action (`InvertibleTransform3.toCollineation`):**
  Constructs an explicit `Collineation (homogeneousIncidence F) (homogeneousIncidence F)`:
  - `toPoint p := canonicalPoint (T.val.applyToPoint p.val) _`
  - `toLine l := canonicalLine (T.inverse.val.pullbackLine l.val) _`
  - **Incidence Preservation (`map_incident_iff`):** 3 lines directly from **Duality Adjointness**:
    $$\langle T(p),\; (T^{-1})^*(l) \rangle \;=\; \langle T^{-1}(T(p)),\; l \rangle \;=\; \langle p,\; l \rangle.$$
- **Projective Group Laws:** `toCollineation_identity`, `toCollineation_compose`, and scalar-kernel invariance `toCollineation_scale` ($\Phi_{s T} = \Phi_T$ for $s \ne 0$).

---

### 2.5 `ReferenceFrame3 F` & Sharp 4-Point Frame Transitivity (`Proofs/LinearAlgebra/FrameTransitivity.lean`)

Package the ordered complete quadrangle as a geometric `ReferenceFrame3 F` (with `standardFrame : ReferenceFrame3 F` carrying $e_1 = [1:0:0], e_2 = [0:1:0], e_3 = [0:0:1], u = [1:1:1]$):

1. **Constructive Existence (`exists_invertibleTransform_of_quadrangle`):**
   Given *any* complete quadrangle $(p_1, p_2, p_3, p_4)$ in `homogeneousIncidence F`:
   - By `grassmann_plucker_syzygy`, $\Delta \cdot p_4 = \alpha \cdot p_1 + \beta \cdot p_2 + \gamma \cdot p_3$ with $\Delta, \alpha, \beta, \gamma \ne 0$.
   - Set $T \triangleq \mathrm{fromColumns}\;(\alpha \cdot p_1)\;(\beta \cdot p_2)\;(\gamma \cdot p_3)$; then $\det(T) = \alpha\beta\gamma\Delta \ne 0$, giving an explicit `InvertibleTransform3 F` whose collineation maps $(e_1, e_2, e_3, u) \mapsto (p_1, p_2, p_3, p_4)$.
2. **Sharpness (`eq_scale_identity_of_fix_standardFrame`):**
   Any `T : InvertibleTransform3 F` whose collineation fixes $(e_1, e_2, e_3, u)$ satisfies `T.val = LinearTransform3.scale s LinearTransform3.identity` for a non-zero scalar `s : F`.
3. **Full Transitivity Corollary:**
   Any two complete quadrangles $(p_1,p_2,p_3,p_4)$ and $(q_1,q_2,q_3,q_4)$ in $\mathbb{P}^2(F)$ are carried onto one another by an explicit `InvertibleTransform3 F`, unique up to non-zero scalar scaling.

---

### 2.6 `PolarityForm3 F` & General Von Staudt Conics (`Proofs/LinearAlgebra/PolarityForm3.lean`)

Define the extrinsic carrier of non-singular symmetric bilinear forms:

$$\mathrm{PolarityForm3}\; F \;\triangleq\; \{ B : \mathrm{BilinearForm3}\; F \mid B.\mathrm{underlying}.\mathrm{transpose} = B.\mathrm{underlying} \;\land\; B.\mathrm{underlying}.\mathrm{determinant} \neq 0 \}.$$

1. **General Von Staudt Polarity (`PolarityForm3.toPolarity`):**
   - `polar p := canonicalLine (B.val.polarCoordinates p.val) _`
   - `pole l := canonicalPoint (B.inverseTransform.val.applyToPoint (dualLine l.val)) _`
   - **La Hire Reciprocity:** 3 lines from **Duality Adjointness** + symmetry (`B.underlying.transpose = B.underlying`).
   - **Conic Bridge:** `(B.toPolarity).isAbsolutePoint p ↔ B.val.isOnConic p.val = true`.
2. **Universal General Oval Theorem (`char ≠ 2`):**
   For **EVERY** `[LawfulField F]` with `1 + 1 ≠ 0` and **EVERY** `B : PolarityForm3 F`:
   $$(B.\mathrm{toPolarity}).\mathrm{IsOvalConic}.$$
   Proved by expanding $B(\alpha a - \beta b, \alpha a - \beta b) = 0$ on any collinear triple $(a, b, c)$ of absolute points, cancelling $(1+1)\alpha\beta \ne 0$ to obtain conjugacy $B(a, b) = 0$, and invoking our **synthetic** `Proofs.Polarity.polar_absolute_disjoint`!
3. **Concrete Instantiations:**
   - `unitConicForm` recovers `unitPolarity F` ($x^2 + y^2 - z^2 = 0$).
   - `circumConicForm` ($yz + zx + xy = 0$, $\det = 2 \ne 0$ whenever `1 + 1 ≠ 0`) produces a certified non-diagonal oval conic passing through $e_1, e_2, e_3$ across `F3`, `F5`, and `ℚ`!

---

## 3. Design Thinking: Rejected Alternatives & Trade-Offs

| Alternative | Why It Is Tempting | Why We Reject It (Standard Violated) |
| :--- | :--- | :--- |
| **1. `Mat3` / `GL3` / `SymGL3` naming** | Brief, conventional textbook abbreviations. | **Violates Frege–Tellman naming discipline:** collapses linear endomorphism ($PAP^{-1}$), bilinear form ($P^T S P$), and reference frame onto one storage-container abbreviation (`Mat3`). |
| **2. `Fin 3 → Fin 3 → F` function-based matrices** | Polymorphic in dimension $n$. | **Hurts Plain-Data Law & Executability:** loses native `deriving DecidableEq, Repr, Inhabited` and requires `Finset.sum` machinery absent from pure `Init`. |
| **3. Proving `determinant_compose` by 729-term expansion** | Direct scalar grind. | **Violates Cold-Read Law & elaboration speed:** ignores our existing alternating trilinear `exteriorBracket`. |
| **4. Chosen Design:** `LinearTransform3` + zero-cost `BilinearForm3` wrapper, private `exteriorBracket` proofs, extrinsic `InvertibleTransform3` / `ReferenceFrame3` / `PolarityForm3` | Single computational engine, sharp Fregean type boundaries preventing invalid composition, natural-language method names, `0 Classical.choice`, public depth `≤ 5/5`. | Specialized to dimension `3` (plane projective geometry $\mathbb{P}^2$)—honoring **Returnability-Before-Generality** until $\mathbb{P}^3$ is needed. |

---

## 4. Trust Harness, Contract 19 & DFT Plan

1. **Frozen Contract 19 (`ProjectiveLinearPrimitivesContract` in `Verify/Challenge.lean`):**
   Stated purely in `Theory/` + `Realizations/` (zero `Proofs/` imports), asserting:
   - **4-Point Frame Transitivity:** Every complete quadrangle in $\mathbb{P}^2(\mathbb{F}_3)$ and $\mathbb{P}^2(\mathbb{F}_5)$ is the image of $(e_1, e_2, e_3, u)$ under a synthetic `Collineation` (and parametrically for every `[LawfulField F]` in `Proofs/LinearAlgebra/FrameTransitivity.lean`).
   - **Non-Diagonal Conic Polarity & Oval (`circumConicForm`):** $yz + zx + xy = 0$ is realized as a synthetic `Polarity` satisfying `IsOvalConic` on $\mathbb{P}^2(\mathbb{F}_3)$, $\mathbb{P}^2(\mathbb{F}_5)$, and infinite $\mathbb{P}^2(\mathbb{Q})$ (`rationalIncidence`).
   - Automatically discovered by `lake exe RealizationsMultiKernel` (`18 → 19` contracts, `16 → 17` comparator `Prop` bindings) across all **6 independent kernels**.
2. **Tier 2 & Tier 3 DFT Suites (`UnitTests/`):**
   - `UnitTests/Unit/LinearTransform3.lean`: `#guard` and unit checks on `F2`, `F3`, `F5`, and `Rational` for `compose`, `transpose`, `determinant`, `adjugate`, `applyToPoint`/`pullbackLine` adjointness, and `circumConicForm` points.
   - `UnitTests/Properties/LinearTransform3Props.lean`: `Plausible` property tests over `F2`, `F3`, `F5`, and bounded `Rational` verifying `determinant_compose`, `compose_adjugate`, duality adjointness, and active falsification showing singular `LinearTransform3` values ($\det = 0$) collapse non-zero triples to `0` (motivating extrinsic `InvertibleTransform3`).

---

## 5. Paired Next Horizon (Ticketed Path 2 — The Synthetic Geometry Spine)

Holding Semple & Kneebone's dual ethos cleanly in view, immediately following Path 1 we ticket **Path 2 (Purely Synthetic Projective Geometry in `Theory/` + `Proofs/`, zero coordinates)**:
1. **Converse of Desargues (`DesarguesAxiom I → DualDesarguesAxiom I`):** Purely synthetic proof that Desargues is self-dual (yielding `¬ DualDesarguesAxiom moultonIncidence`).
2. **Synthetic Polarity Geometry (`Proofs/Polarity.lean` extension):** Pole of a chord = meet of its two tangents; self-polar triangles and their duality.
3. **Von Staudt's Harmonic Conjugates (`Theory/Harmonic.lean`):** Quadrangular `IsHarmonic I a b c d`, **Fano ↔ harmonic separation**, and **Desargues → uniqueness of the fourth harmonic point**.
4. **Hessenberg's Theorem (`PappusAxiom I → DesarguesAxiom I`):** Purely synthetic proof uniting our two configuration axioms (yielding `¬ PappusAxiom moultonIncidence`).

---

## 6. Pre-Flight Standards Rehearsal

| Standard / Ethos | Pre-Flight Check for Path 1 |
| :--- | :--- |
| **`module` From Day One** | Every new file (`Realizations/{LinearTransform3,BilinearForm3}.lean`, `Proofs/LinearAlgebra/*.lean`) starts with `module`, strict minimal `public import`s, private proof helpers (`import Proofs.Projective.Exterior`, `import Proofs.Algebra.FieldLemmas`). |
| **Decomposition Ethos** | Small single-purpose lemmas (~5–25 lines), shallow nesting, **zero `if ... else if ... else` ladders**, vertical breathing room well under the `≤ 350`-line anti-monolith guardrail. |
| **Frege–Tellman & Plain-Data Law** | Distinct senses (`LinearTransform3` vs. `BilinearForm3` vs. `ReferenceFrame3`), `0 Prop` fields in `Realizations/`, `0 noncomputable`, `deriving DecidableEq, Repr, Inhabited`. |
| **Zero-Magic Law** | Zero new typeclasses (`InvertibleTransform3`, `PolarityForm3` are explicit extrinsic subtypes); zero new global `@[simp]` pollution. |
| **2D Modularity Ceilings** | `Realizations/LinearTransform3.lean` depth `2/3`, `Realizations/BilinearForm3.lean` depth `3/3`; `Proofs/LinearAlgebra/{LinearTransform3Laws,InvertibleTransform3,PolarityForm3}` public depth `4/5`, `FrameTransitivity` public depth `5/5`; total depth `≤ 8/10`; zero internal barrel imports. |
| **Strict Constructivity & 6-Kernel Replay** | `0 Classical.choice` (`[propext, Quot.sound]`), `0 sorryAx`, auto-discovered as Contract 19 across all 6 independent kernels. |
