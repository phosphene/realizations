---
uri: realizations.docs/linear-algebra-primitives-design
title: "Concrete Algebraic Primitives: LinearTransform3, BilinearForm3, Projective Descent, Frame Transitivity & PolarityForm3"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: proposed
updated: 2026-12-23
tags:
  - literate-design
  - linear-algebra
  - linear-transform3
  - bilinear-form3
  - projective-descent
  - frame-transitivity
  - polarity
  - frege-tellman
  - semple-kneebone
  - klein-erlangen
  - plain-data-law
  - constructivity
---

# Concrete Algebraic Primitives: `LinearTransform3`, `BilinearForm3`, Projective Descent, Sharp Frame Transitivity & `PolarityForm3`

> *"Projective geometry is a subject that lends itself naturally to algebraic treatment, and we have had no hesitation in developing it in this way—both because to do so affords a simple means of giving mathematical precision to intuitive geometrical concepts and arguments, and also because the extent to which algebra is now used in almost all branches of mathematics makes it reasonable to assume that the reader already possesses a working knowledge of its methods. We have accordingly taken for granted acquaintance with the elements of linear algebra and the calculus of matrices..."*  
> — **J. G. Semple & G. T. Kneebone**, *Algebraic Projective Geometry*, Preface (Oxford University Press, 1952)

> *"Nothing, in our opinion, could be more undesirable than that this traditionally elegant subject should be allowed to take on the appearance of being merely a dressing-room in which algebra is decked out in geometrical phraseology. We have, therefore, tried to show that although the basis of the formal structure is algebraic, the structure itself is thoroughgoing geometry, inasmuch as its concepts, its methods, and its results are all essentially dependent on geometrical ideas."*  
> — **J. G. Semple & G. T. Kneebone**, *Algebraic Projective Geometry*, Preface (1952)

This Phosphene literate design document specifies **Path 1 of our Dual-Path Architecture**: formalizing **linear algebra as a concrete background realization** (in Semple & Kneebone's exact sense) under **Frege–Tellman naming and type-boundary discipline**, strictly in pure Lean 4 `Init`, with **`module` from day one**, **`0 Classical.choice`**, **`0 noncomputable`** in `Realizations/`, small flat lemmas (zero `if ... else if ... else` ladders), and full 6-kernel independent replay. It also tickets **Path 2 (The Synthetic Geometry Spine)** as our paired next horizon.

---

## Hot Lookup Table: The Frege–Tellman Naming Stack

| Layer | Type / Module Name | Mathematical Role & Fregean *Sinn* (with NL Gloss) | Primary Invariant |
| :--- | :--- | :--- | :--- |
| **0. Dual Pairing & $\Lambda^3 V$** | `incidencePairing`, `exteriorBracket` (`Realizations/ProjectivePlane.lean`) | Pure-`Type` canonical duality pairing $\langle p, l\rangle$ and alternating trilinear bracket $[u, v, w] = \langle w, u \wedge v\rangle$. | Promoted to Layer 1c (`0 Prop`, `0 noncomputable`); zero DAG increase (`1/3`) |
| **1. Core Endomorphism** | `LinearTransform3 F` (`Realizations/LinearTransform3.lean`) | Plain-data linear endomorphism $F^3 \to F^3$ (transforms by similarity $PAP^{-1}$; co-equal `applyToPoint` and `pullbackLine`; `determinant` & `adjugate` definitionally built on `exteriorBracket` & `join`). | Flat 9-scalar `Type`, `0 Prop`, `0 noncomputable`, executable on `F2`/`F3`/`F5`/`ℚ`, depth `2/3` |
| **2. Bilinear Pairing** | `BilinearForm3 F` (`Realizations/BilinearForm3.lean`) | Plain-data wrapper around `LinearTransform3 F` representing $F^3 \times F^3 \to F$ (transforms by congruence $P^T S P$; exposes `evaluate`, `quadraticValue`, `isOnConic`, `polarCoordinates`). | Zero-cost wrapper preventing bilinear forms from being composed as collineations; depth `3/3` |
| **3. Algebraic Laws** | `Proofs/LinearAlgebra/LinearTransform3Laws.lean` | Core identities proved once via private exterior algebra: **duality adjointness** $\langle T(p), l\rangle = \langle p, T^*(l)\rangle$, $T \circ \operatorname{adj}(T) = (\det T)\cdot I$, and $\det(T \circ U) = \det(T)\det(U)$. | Definitional `determinant`/`adjugate` bridge (`rfl`); zero 729-term grind; public depth `4/5` |
| **4. Projective Descent** | `Proofs/Projective/CanonicalProps.lean` *(or `ProjectiveDescent.lean`)* | Reusable descent seam $F^3 \setminus \{0\} \twoheadrightarrow \mathbb{P}^2(F)$: scalar absorption (`canonicalPoint_scale`, `canonicalLine_scale`), idempotence, and incidence invariance. | One shared bridge used by `InvertibleTransform3`, `FrameTransitivity`, and `PolarityForm3` |
| **5. Invertible Group** | `InvertibleTransform3 F` (`Proofs/LinearAlgebra/InvertibleTransform3.lean`) | Extrinsic subtype of `LinearTransform3 F` with `determinant ≠ 0`, computable `inverse`, group laws, and `toCollineation : Collineation (homogeneousIncidence F) _`. | Realizes $\mathrm{PGL}_3(F)$ via Klein's Erlangen action; public depth `4/5` |
| **6. Frame Transitivity** | `ReferenceFrame3 F` (`Proofs/LinearAlgebra/FrameTransitivity.lean`) | Constructive lift from any complete quadrangle $(p_1, p_2, p_3, p_4)$ to an `InvertibleTransform3 F` carrying the standard frame $(e_1, e_2, e_3, u)$ onto it, unique up to scalar scaling. | Semple & Kneebone Ch. II/III sharp 4-point transitivity; public depth `5/5` |
| **7. Conic Polarities** | `PolarityForm3 F` (`Proofs/LinearAlgebra/PolarityForm3.lean`) | Extrinsic subtype of `BilinearForm3 F` with `transpose = self` and `determinant ≠ 0`, mapping to a synthetic `Polarity` and proving `IsOvalConic` whenever `1 + 1 ≠ 0`. | Generalizes `unitPolarity` to *every* non-singular projective conic; public depth `4/5` |
| **8. Frozen Contract & DRT** | `Verify/Challenge.lean` & `UnitTests/{Unit,Properties}/LinearTransform3*` | Contract 19 (`ProjectiveLinearPrimitivesContract`) + finite/bounded-rational `Plausible` + singular-transform falsification. | Zero `Proofs` in `Challenge`; auto-discovered across all 6 kernels |

---

## 1. Four Architectural Pillars & Intellectual Genealogy

Designing linear algebra as a **concrete background realization** (in Semple & Kneebone's sense) means building a focused geometric engine rather than a miniature general-purpose matrix library. Every primitive earns its place by directly serving projective incidence, symmetry, or polarity while staying executable across `F2`, `F3`, `F5`, and `ℚ`.

### Pillar 1 — Organize Around the Dual Pair $(V, V^*, \langle \cdot, \cdot \rangle)$
In projective geometry, the fundamental object is not an isolated endomorphism $V \to V$, but the canonical incidence pairing $\langle p, l \rangle$. Every `LinearTransform3 F` therefore exposes two co-equal actions:
- **Forward point pushforward:** `T.applyToPoint p` ($p \mapsto T p$)
- **Contravariant line pullback:** `T.pullbackLine l` ($l \mapsto T^T l$)

**Duality adjointness**—$\langle T(p), l \rangle = \langle p, T^*(l) \rangle$—becomes the single algebraic hinge of the entire stack: it immediately proves incidence preservation for collineations via $(T^{-1})^*$ and La Hire reciprocity for polarities when $S^T = S$.

### Pillar 2 — Treat Exterior Algebra ($\Lambda^3 V$) as the Computational Backbone
Promoting pure-`Type` `incidencePairing` and `exteriorBracket` into `Realizations/ProjectivePlane.lean` (right alongside `join` and `meet`, at zero DAG cost: depth stays `1/3`) makes the entire matrix engine **definitionally (`rfl`)** grounded in exterior algebra:
- **Determinant as signed volume:** `T.determinant := exteriorBracket T.col1 T.col2 T.col3`
- **Adjugate as cross-product rows:** `T.adjugate := fromRows (join T.col2 T.col3) (join T.col3 T.col1) (join T.col1 T.col2)`
- **Bilinear evaluation as pairing:** `B.evaluate p q := incidencePairing p (B.polarCoordinates q)`

As a result, `adjugate_compose`, `compose_adjugate`, and `determinant_compose` fall directly out of alternating trilinearity in a handful of lines, and `UnitTests/` gains direct executable access to `exteriorBracket` and `incidencePairing`.

### Pillar 3 — Isolate the Projective Descent Seam ($F^3 \setminus \{0\} \twoheadrightarrow \mathbb{P}^2(F)$)
Linear algebra lives in $F^3$, whereas synthetic targets (`Collineation`, `Polarity`) live on canonicalized projective points and lines (`HomogeneousPoint F`, `HomogeneousLine F`). Factoring this boundary into one small, reusable descent interface—scalar absorption (`canonicalPoint_scale`, `canonicalLine_scale`), canonical idempotence (`canonicalPoint_self`, `canonicalLine_self`), and incidence descent (`incident_canonicalPoint_iff`, `incident_canonicalLine_iff`)—ensures `InvertibleTransform3`, `FrameTransitivity`, and `PolarityForm3` all cross from $F^3$ into $\mathbb{P}^2(F)$ through the exact same bridge with zero repeated canonicalization boilerplate.

### Pillar 4 — Keep `Realizations/` Executable as a Geometric Laboratory
Holding `Realizations/` strictly to plain data (`0 Prop`, `0 noncomputable`, `deriving DecidableEq, Repr, Inhabited`) turns the linear-algebra layer into an interactive oracle over `F2`, `F3`, `F5`, and `ℚ`: computing collineation orbits, testing frame-normalization transforms, and enumerating conic points via `isOnConic` before writing a single synthetic proof—directly feeding **Path 2 (The Synthetic Geometry Spine)**.

### Frege & Zach Tellman Naming Discipline (Why Not `Mat3` / `GL3` / `SymGL3`)
- **Frege's *Sinn* vs. *Bedeutung*:** Nine scalars in a $3 \times 3$ array are the *reference*. In projective geometry, that same reference carries three incompatible *senses*: a linear endomorphism ($P A P^{-1}$: `LinearTransform3 F`), a bilinear/quadratic pairing ($P^T S P$: `BilinearForm3 F`), and a projective coordinate frame (`ReferenceFrame3 F`). Calling all three `Mat3` erases their distinct mathematical roles.
- **Tellman's Narrow vs. Broad Naming (*Elements of Clojure*):** Narrow, role-specific names (`LinearTransform3`, `InvertibleTransform3`, `BilinearForm3`, `PolarityForm3`, `ReferenceFrame3`) make invalid operations (such as composing two bilinear forms as collineations) visibly awkward before the typechecker even runs.
- **Frege's Saturated vs. Unsaturated:** `PointCoordinates F` is a saturated object; `LinearTransform3 F` and `BilinearForm3 F` are unsaturated actions whose natural-language method names (`T.applyToPoint p`, `T.pullbackLine l`, `B.evaluate p q`, `B.isOnConic p`) keep geometric intent transparent at every call site.

---

## 2. Formalisms (Mathematical & Type-Theoretic Specification)

### 2.1 Layer 1c Promotion (`Realizations/ProjectivePlane.lean`, depth `1/3`)
```lean
/-- Natural, metric-free duality pairing `⟨p, l⟩ = l.a * p.x + l.b * p.y + l.c * p.z`. -/
def incidencePairing (p : PointCoordinates F) (l : LineCoordinates F) : F :=
  l.a * p.x + l.b * p.y + l.c * p.z

/-- Alternating trilinear exterior bracket `[u, v, w] = ⟨w, u ∧ v⟩ ∈ Λ³V ≅ F`. -/
def exteriorBracket (u v w : PointCoordinates F) : F :=
  incidencePairing w (join u v)
```
`incidentBool p l := incidencePairing p l == 0` stays definitionally identical, and `Proofs/Projective/{Pairing,Exterior}.lean` re-export them via `abbrev` so all 44 existing `Proofs/` modules compile untouched.

### 2.2 Plain-Data `LinearTransform3 F` (`Realizations/LinearTransform3.lean`, depth `2/3`)
```lean
structure LinearTransform3 (F : Type) where
  a11 : F; a12 : F; a13 : F
  a21 : F; a22 : F; a23 : F
  a31 : F; a32 : F; a33 : F
  deriving DecidableEq, Repr, Inhabited
```
Core executable operations over any `[ComputableField F]`:
- Constructors/Projections: `identity`, `diagonal d₁ d₂ d₃`, `fromColumns u v w`, `fromRows l m n`, `col1`, `col2`, `col3`.
- Operations: `compose`, `transpose`, `scale s T`.
- Co-equal Dual Actions: `applyToPoint T p`, `pullbackLine T l` (`T.transpose` acting on line coordinates).
- Exterior Backbone (definitional `rfl`):
  - `determinant T := exteriorBracket T.col1 T.col2 T.col3`
  - `adjugate T := fromRows (join T.col2 T.col3) (join T.col3 T.col1) (join T.col1 T.col2)`

### 2.3 Plain-Data `BilinearForm3 F` (`Realizations/BilinearForm3.lean`, depth `3/3`)
```lean
structure BilinearForm3 (F : Type) where
  underlying : LinearTransform3 F
  deriving DecidableEq, Repr, Inhabited
```
Exposing strictly pairing-role methods (`0 Prop`, `0 noncomputable`):
- `polarCoordinates B p := dualPoint (B.underlying.applyToPoint p)`
- `evaluate B p q := incidencePairing p (B.polarCoordinates q)`
- `quadraticValue B p := B.evaluate p p`
- `isOnConic B p := (B.quadraticValue p == 0)`
- Canonical forms: `unitConicForm` ($\mathrm{diag}(1,1,-1)$ for $x^2+y^2-z^2=0$) and `circumConicForm` ($\begin{pmatrix}0&1&1\\1&0&1\\1&1&0\end{pmatrix}$ for $yz+zx+xy=0$).

### 2.4 Constructive Laws (`Proofs/LinearAlgebra/LinearTransform3Laws.lean`, public depth `4/5`)
Proved once on `LinearTransform3 F` with `import Proofs.Projective.Exterior` **private**:
1. **Duality Adjointness:** `incidencePairing (T.applyToPoint p) l = incidencePairing p (T.pullbackLine l)`
2. **Adjugate Identities (6 lines via `exteriorBracket`):**
   - `T.adjugate.compose T = LinearTransform3.scale T.determinant LinearTransform3.identity`
   - `T.compose T.adjugate = LinearTransform3.scale T.determinant LinearTransform3.identity`
3. **Determinant Multiplicativity (trilinearity of $\Lambda^3 V$):**
   - `(T.compose U).determinant = T.determinant * U.determinant`
   - `T.transpose.determinant = T.determinant`

### 2.5 Projective Descent Seam (`Proofs/Projective/CanonicalProps.lean`)
Reusable scalar-absorption & idempotence lemmas isolating $F^3 \setminus \{0\} \twoheadrightarrow \mathbb{P}^2(F)$:
- `canonicalPoint_scale {v} {s} (hs : s ≠ 0) (hv : v ≠ ⟨0,0,0⟩) (hsv : scalePoint v s ≠ ⟨0,0,0⟩) : canonicalPoint (scalePoint v s) hsv = canonicalPoint v hv`
- `canonicalPoint_self (p : HomogeneousPoint F) : canonicalPoint p.val (canonical_ne_zero p) = p`
- `canonicalLine_scale` & `canonicalLine_self` (exact duals via `dualHomogeneousPoint`)
- `incident_canonicalPoint_iff {v} (hv : v ≠ ⟨0,0,0⟩) (l : HomogeneousLine F) : Incident (canonicalPoint v hv) l ↔ incidencePairing v l.val = 0`

### 2.6 `InvertibleTransform3 F`, `ReferenceFrame3 F` & `PolarityForm3 F`
- **`InvertibleTransform3 F`** (`Proofs/LinearAlgebra/InvertibleTransform3.lean`, public depth `4/5`):
  Extrinsic `{ transform : LinearTransform3 F // transform.determinant ≠ 0 }`, computable `inverse := scale (inv det) adjugate`, group laws, and `toCollineation : Collineation (homogeneousIncidence F) (homogeneousIncidence F)` with `toPoint p := canonicalPoint (T.val.applyToPoint p.val) _` and `toLine l := canonicalLine (T.inverse.val.pullbackLine l.val) _`.
- **`ReferenceFrame3 F`** (`Proofs/LinearAlgebra/FrameTransitivity.lean`, public depth `5/5`):
  Standard frame $(e_1, e_2, e_3, u)$, constructive lift `ofQuadrangle` producing `T : InvertibleTransform3 F` mapping $(e_1, e_2, e_3, u) \mapsto (p_1, p_2, p_3, p_4)$ via `fromColumns (α•p₁) (β•p₂) (γ•p₃)`, and sharpness `eq_scale_identity_of_fix_standardFrame`.
- **`PolarityForm3 F`** (`Proofs/LinearAlgebra/PolarityForm3.lean`, public depth `4/5`):
  Extrinsic `{ form : BilinearForm3 F // form.underlying.transpose = form.underlying ∧ form.underlying.determinant ≠ 0 }`, `toPolarity : Polarity (homogeneousIncidence F)` with `isAbsolutePoint p ↔ B.val.isOnConic p.val = true`, and universal `isOvalConic` whenever `1 + 1 ≠ 0` (invoking synthetic `Proofs.Polarity.polar_absolute_disjoint`!).

---

## 3. Design Thinking: Rejected Alternatives & Trade-Offs

| Alternative | Why It Is Tempting | Why We Reject It (Standard Violated) |
| :--- | :--- | :--- |
| **1. `Mat3` / `GL3` / `SymGL3` naming** | Brief, conventional textbook abbreviations. | **Violates Frege–Tellman naming discipline:** collapses linear endomorphism ($PAP^{-1}$), bilinear form ($P^T S P$), and reference frame onto one storage-container abbreviation. |
| **2. Keeping `exteriorBracket` solely in `Proofs/` and duplicating cofactor formulas in `Realizations/`** | Avoids a 6-line edit to `Realizations/ProjectivePlane.lean`. | **Creates unnecessary bridge boilerplate & weakens Layer 1c laboratory:** promoting pure-`Type` `incidencePairing`/`exteriorBracket` to `ProjectivePlane.lean` keeps depth `1/3` and makes `determinant`/`adjugate`/`evaluate` definitionally `rfl`. |
| **3. `Fin 3 → Fin 3 → F` function-based matrices** | Polymorphic in dimension $n$. | **Hurts Plain-Data Law & Executability:** loses native `deriving DecidableEq, Repr, Inhabited` and requires `Finset.sum` absent from pure `Init`. |
| **4. Chosen Design:** Layer 1c `exteriorBracket` + `LinearTransform3` + `BilinearForm3`, explicit Projective Descent seam, extrinsic `InvertibleTransform3` / `ReferenceFrame3` / `PolarityForm3` | Definitional exterior backbone, sharp Fregean type boundaries, zero repeated canonicalization glue, `0 Classical.choice`, public depth `≤ 5/5`. | Specialized to dimension `3` (plane projective geometry $\mathbb{P}^2$)—honoring **Returnability-Before-Generality** until $\mathbb{P}^3$ is needed. |

---

## 4. Trust Harness, Contract 19 & DFT Plan

1. **Frozen Contract 19 (`ProjectiveLinearPrimitivesContract` in `Verify/Challenge.lean`):**
   Stated purely in `Theory/` + `Realizations/` (zero `Proofs/` imports), asserting:
   - **4-Point Frame Transitivity:** Every complete quadrangle in $\mathbb{P}^2(\mathbb{F}_3)$ and $\mathbb{P}^2(\mathbb{F}_5)$ is the image of $(e_1, e_2, e_3, u)$ under a synthetic `Collineation` (and parametrically for every `[LawfulField F]` in `FrameTransitivity.lean`).
   - **Non-Diagonal Conic Polarity & Oval (`circumConicForm`):** $yz + zx + xy = 0$ is realized as a synthetic `Polarity` satisfying `IsOvalConic` on $\mathbb{P}^2(\mathbb{F}_3)$, $\mathbb{P}^2(\mathbb{F}_5)$, and infinite $\mathbb{P}^2(\mathbb{Q})$ (`rationalIncidence`).
   - Auto-discovered by `lake exe RealizationsMultiKernel` (`18 → 19` contracts, `16 → 17` comparator `Prop` bindings) across all **6 independent kernels**.
2. **Tier 2 & Tier 3 DFT Suites (`UnitTests/`):**
   - `UnitTests/Unit/LinearTransform3.lean`: `#guard` and unit checks on `F2`, `F3`, `F5`, and `Rational` for `compose`, `transpose`, `determinant`, `adjugate`, `applyToPoint`/`pullbackLine` adjointness, `exteriorBracket`, and `circumConicForm`.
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
| **2D Modularity Ceilings** | `Realizations/ProjectivePlane.lean` depth `1/3`, `Realizations/LinearTransform3.lean` depth `2/3`, `Realizations/BilinearForm3.lean` depth `3/3`; `Proofs/LinearAlgebra/{LinearTransform3Laws,InvertibleTransform3,PolarityForm3}` public depth `4/5`, `FrameTransitivity` public depth `5/5`; total depth `≤ 8/10`; zero internal barrel imports. |
| **Strict Constructivity & 6-Kernel Replay** | `0 Classical.choice` (`[propext, Quot.sound]`), `0 sorryAx`, auto-discovered as Contract 19 across all 6 independent kernels. |
