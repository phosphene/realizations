---
uri: realizations.docs/moulton-plane-design
title: "Refracting the Euclidean Plane: Formalisms, Genealogies & Design Thinking for the Rational Moulton Plane ℳ(ℚ)"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: accepted
updated: 2026-12-22
tags:
  - literate-design
  - moulton-plane
  - non-desarguesian
  - syntactic-independence
  - ordered-rationals
  - plain-data-law
  - constructivity
  - hilbert
  - avigad
  - semple-kneebone
---

# Refracting the Euclidean Plane: Formalisms, Genealogies & Design Thinking for the Rational Moulton Plane $\mathcal{M}(\mathbb{Q})$

> *"In space of three dimensions Desargues's theorem can be proved from the incidence axioms alone; in the plane, however, it is independent of those axioms—as Moulton's simple non-Desarguesian plane proves beyond doubt."*  
> — **J. G. Semple & G. T. Kneebone**, *Algebraic Projective Geometry* (Oxford University Press, 1952)

> *"A formal system is not an arbitrary game of symbols; its axioms isolate genuine structural boundaries, and independence proofs exhibit concrete mathematical worlds where one boundary holds while the next gives way."*  
> — **Jeremy Avigad**, *Mathematical Logic and Computation* (Cambridge University Press, 2022)

This literate design document records the mathematical formalisms, intellectual genealogies, rejected alternatives, concrete counterexample witness, and Phosphene standards rehearsal for constructing the **Rational Moulton Plane $\mathcal{M}(\mathbb{Q})$** and establishing **Complete Two-Sided Syntactic Independence of `DesarguesAxiom`**—strictly within pure Lean 4 `Init`, with **`0 Classical.choice`**, **`0 noncomputable`** in `Realizations/`, **zero modifications to `Theory/` or `Proofs/Projective/*`**, and full 6-kernel independent replay.

---

## Hot Lookup Table

| Architectural Concept | Intellectual / Mathematical Genealogy | Target Module | Primary Invariant |
| :--- | :--- | :--- | :--- |
| Monotone Warps $\psi(x)$ & $\chi(m)$ | Forest Ray Moulton (1902), *Trans. AMS* 3, pp. 192–195 | `Realizations/Moulton.lean` & `Proofs/Moulton/Plane.lean` | Single closed-form join/meet; zero straddling-axis case explosion |
| Plain-Data Projective Completion | Bundled `IncidenceStructure` (`ADR-010`) + Plain-Data Law (`ADR-006`) | `Realizations/Moulton.lean` | Inductive `MoultonPoint`/`MoultonLine`, `0 Prop`, `0 noncomputable`, zero quotienting |
| Constructive Order on $\mathbb{Q}$ | Ordered prime field $\mathbb{Q}$ (`ADR-012` `leBool`/`ltBool` hooks) | `Proofs/Algebra/RationalOrder.lean` | Strict total order + field-order compatibility, `0 Classical.choice` |
| Purely Constructive Plane Proof | Hilbert *Grundlagen* Ch. V (`IsProjectivePlane` without Desargues) | `Proofs/Moulton/Plane.lean` | `IsProjectivePlane moultonIncidenceQ`, `≤ 160` lines, public DAG `≤ 5` |
| Affine-Translate Non-Desargues Witness | Snell-refraction breakdown of Euclidean translation symmetry | `Proofs/Moulton/NonDesargues.lean` | 7 integer vertices + $o = \mathrm{idealSlope}\,0 \implies q = (-4, 4) \notin H_\infty$ |
| `Proofs`-Free Contract Transfer | Synthetic `Collineation` (`Theory/Polarity.lean`, `CollineationTransfer`) | `Verify/Challenge.lean` & `Verify/Solution.lean` | Contract 18 (`DesarguesIndependenceContract`), zero `Proofs` in `Challenge` |
| Ledger & Infinite-Carrier DRT | Phosphene 5-Tier Pyramid + `COORD-002` promotion | `Ledger/facts/COORD-002.md` & `UnitTests/{Unit,Properties}/Moulton*` | Bounded `Plausible` join/meet + active falsification + 6 kernel-checked cards |

---

## 1. Intellectual Genealogy: Why Moulton's Plane Is the Sharpest Next Boundary

Post-PR #16, our repository's syntactic independence scorecard across `Theory/`'s open-world projective axioms stands as follows:

| Open-World Axiom | Positive Model ($\vDash \varphi$) | Negative Model ($\vDash \neg\varphi$) | Syntactic Independence |
| :--- | :--- | :--- | :--- |
| `IsProjectivePlane` | $\mathbb{P}^2(\mathbb{F}_2), \mathbb{P}^2(\mathbb{F}_3), \mathbb{P}^2(\mathbb{F}_5), \mathbb{P}^2(\mathbb{Q})$ | `rawCoordinatesIncidence F2` | **Sharp & Non-Vacuous** |
| `FanoAxiom` | $\mathbb{P}^2(\mathbb{F}_3), \mathbb{P}^2(\mathbb{F}_5), \mathbb{P}^2(\mathbb{Q})$ | $\mathbb{P}^2(\mathbb{F}_2)$ | **Complete Two-Sided** |
| `Polarity.IsOvalConic` | `unitPolarity` on $\mathbb{F}_5, \mathbb{Q}$ | `unitPolarity` on $\mathbb{F}_2$ | **Complete Two-Sided** |
| **`DesarguesAxiom`** | $\mathbb{P}^2(\mathbb{F}_3), \mathbb{P}^2(\mathbb{F}_5), \mathbb{P}^2(\mathbb{Q})$ | *(missing)* | **One-Sided** |
| **`PappusAxiom`** | $\mathbb{P}^2(\mathbb{F}_3), \mathbb{P}^2(\mathbb{F}_5), \mathbb{P}^2(\mathbb{Q})$ | *(missing)* | **One-Sided** |

1. **Hilbert's *Grundlagen der Geometrie* (1899) & Moulton's Simplification (1902):**
   In 1899, David Hilbert exhibited the first non-Desarguesian plane geometry by deforming straight lines inside an ellipse into circular arcs—a tour de force that nevertheless required analytic curves and transcendental roots. Three years later, the astronomer Forest Ray Moulton (*"A Simple Non-Desarguesian Plane Geometry"*, *Trans. AMS* 3, 1902) stripped the construction down to pure piecewise-linear arithmetic: keep the Euclidean plane $\mathbb{R}^2$ (or any ordered field such as $\mathbb{Q}^2$) and **refract** lines of negative slope as they cross the coordinate axis by a constant positive factor $k \neq 1$.
2. **Breaking Coordinate Homogeneity Without Leaving Pure `Init`:**
   Every projective plane certified in `phosphene/realizations` so far is a linear coordinate space $\mathbb{P}^2(F)$ over a commutative field, where incidence is bilinear ($ax + by + cz = 0$) and Desargues holds automatically. Moulton's plane proves **constructively and inside the exact same kernel** that `Theory.Incidence.IsProjectivePlane` genuinely admits non-linearizable geometries that cannot be embedded in any 3-dimensional projective space $\mathbb{P}^3(D)$.
3. **Validating `ADR-010` (`structure` Over `class`) and `ADR-012` (Ordered `Rational`):**
   - `ADR-010` replaced unbundled geometric typeclasses with bundled `IncidenceStructure` values *precisely* so two distinct projective planes—classical $\mathbb{P}^2(\mathbb{Q})$ and refracted $\mathcal{M}(\mathbb{Q})$—can coexist cleanly over the same underlying rational carrier $\mathbb{Q}$ without typeclass diamond conflicts.
   - `ADR-012` deliberately included `Rational.leBool` and `Rational.ltBool` in `Realizations/Rational.lean` as the exact order hook required by Moulton's refraction law.
4. **Why Moulton Precedes Hamilton's Quaternions $\mathbb{H}_{\mathbb{Q}}$:**
   By **Returnability-Before-Generality**, Moulton requires *zero* changes to `Theory/` or `Proofs/Projective/*`, directly closes the one-sided gap on `DesarguesAxiom`, and yields a concrete 7-point integer counterexample testable by `decide` and `Plausible`. By contrast, separating `PappusAxiom` from `DesarguesAxiom` via $\mathbb{H}_{\mathbb{Q}}$ requires generalizing linear algebra to non-commutative division rings (`LawfulDivisionRing`)—a larger arc cleanly deferred until Desargues independence is settled.

---

## 2. Formalisms (Mathematical & Type-Theoretic Specification)

### 2.1 The Two-Warp Formulation ($\psi$ and $\chi$)

Fix the refraction factor $k = 2$ (multiplying by $2$ avoids introducing extra denominator powers of $2$ on integer coordinates). On the ordered field $\mathbb{Q}$ (`ReducedRational`), define two **strictly increasing, sign-preserving, zero-fixing bijections**:

$$\psi(x) \triangleq \begin{cases} 2x & \text{if } x > 0 \\ x & \text{if } x \le 0, \end{cases}
\qquad
\chi(m) \triangleq \begin{cases} 2m & \text{if } m < 0 \\ m & \text{if } m \ge 0. \end{cases}$$

A non-vertical Moulton line with nominal slope $m \in \mathbb{Q}$ and $y$-intercept $b \in \mathbb{Q}$ is the graph of the piecewise-linear function $f_{m,b} : \mathbb{Q} \to \mathbb{Q}$:

$$f_{m,b}(x) \triangleq \begin{cases} 2m \cdot x + b & \text{if } m < 0 \land x > 0 \\ m \cdot x + b & \text{otherwise.} \end{cases}$$

**Key Dual Factorization Identity:**
$$f_{m,b}(x) \;=\; \begin{cases} m \cdot \psi(x) + b & \text{if } m < 0 \\ m \cdot x + b & \text{if } m \ge 0 \end{cases}
\;=\; \begin{cases} \chi(m) \cdot x + b & \text{if } x > 0 \\ m \cdot x + b & \text{if } x \le 0. \end{cases}$$

#### Natural Language Gloss
Reading $f_{m,b}(x)$ in its **point-warp form** ($\psi(x)$) freezes the bend on $x$ whenever $m < 0$, making the line *linear in $(m, b)$* once the sign of $m$ is known. Reading it in its **slope-warp form** ($\chi(m)$) freezes the bend on $m$ whenever $x > 0$, making the difference of two lines strictly monotone across $x = 0$. This symmetry collapses both projective incidence axioms into elementary ordered-field algebra with **zero straddling-axis case explosion**.

---

### 2.2 Constructive Proof Architecture for `IsProjectivePlane`

#### Monotonicity Lemmas (Sub-Layer P1 in `Proofs/Moulton/Plane.lean`)
1. $\forall x_1, x_2 \in \mathbb{Q},\quad x_1 < x_2 \implies \psi(x_1) < \psi(x_2)$.
2. $\forall m_1, m_2 \in \mathbb{Q},\quad m_1 < m_2 \implies \chi(m_1) < \chi(m_2)$.
3. Sign-matching corollary: for $m_1 \ne m_2$, the slopes $s_- = m_1 - m_2$ (on $x \le 0$) and $s_+ = \chi(m_1) - \chi(m_2)$ (on $x > 0$) are both non-zero and carry the **exact same strict sign**:
   $$m_1 < m_2 \iff \chi(m_1) < \chi(m_2).$$

#### Axiom 1: Unique Join of Two Distinct Affine Points $(x_1, y_1) \ne (x_2, y_2)$
- **Vertical case ($x_1 = x_2$):** The unique joining line is `vertical x₁`. No sloped line $(m, b)$ can pass through both because $f_{m,b}$ is single-valued ($y_1 = f_{m,b}(x_1) = y_2$, contradiction).
- **Non-vertical case ($x_1 \ne x_2$):** By symmetry (ordering endpoints so $x_1 < x_2$, or computing $(y_2 - y_1)/(x_2 - x_1)$ directly):
  - **Subcase $y_1 \le y_2$:** Any sloped line through both must have $m \ge 0$ (if $m < 0$, then $\psi(x_1) < \psi(x_2) \implies m\psi(x_1) > m\psi(x_2) \implies y_1 > y_2$, contradiction). Hence $m = \frac{y_2 - y_1}{x_2 - x_1} \ge 0$ and $b = y_1 - m x_1$ is **unique**.
  - **Subcase $y_1 > y_2$:** Any sloped line through both must have $m < 0$ (if $m \ge 0$, then $y_2 - y_1 = m(x_2 - x_1) \ge 0$, contradiction). Since $\psi(x_1) < \psi(x_2)$, the unique solution is:
    $$m = \frac{y_2 - y_1}{\psi(x_2) - \psi(x_1)} < 0, \qquad b = y_1 - m \cdot \psi(x_1).$$
- **Ideal / mixed pairs:**
  - `affine x y` and `idealSlope m` $\implies$ unique `sloped m (y - f_{m,0}(x))`.
  - `affine x y` and `idealVertical` $\implies$ unique `vertical x`.
  - Any two distinct ideal points $\implies$ unique `lineAtInfinity`.

#### Axiom 2: Unique Meet of Two Distinct Lines
- **Parallel sloped lines** (`sloped m b₁`, `sloped m b₂`, $b_1 \ne b_2$): unique meet is `idealSlope m` (no affine $x$ can satisfy $f_{m,0}(x) + b_1 = f_{m,0}(x) + b_2$).
- **Two distinct vertical lines** (`vertical c₁`, `vertical c₂`, $c_1 \ne c_2$): unique meet is `idealVertical`.
- **Vertical `vertical c` and sloped `sloped m b`:** unique meet is `affine c (f_{m,b}(c))`.
- **`lineAtInfinity` and any affine line:** unique meet is its corresponding ideal point (`idealSlope m` or `idealVertical`).
- **Non-parallel sloped lines** (`sloped m₁ b₁`, `sloped m₂ b₂`, $m_1 \ne m_2$):
  Define the candidate left-half-plane root $x_- \triangleq \frac{b_2 - b_1}{m_1 - m_2}$ and right-half-plane root $x_+ \triangleq \frac{b_2 - b_1}{\chi(m_1) - \chi(m_2)}$.
  Because $m_1 - m_2$ and $\chi(m_1) - \chi(m_2)$ have the **same strict sign**, $x_- > 0 \iff x_+ > 0$ and $x_- \le 0 \iff x_+ \le 0$. Therefore:
  - If $x_- \le 0$: $x = x_-$ satisfies $f_{m_1,b_1}(x_-) = f_{m_2,b_2}(x_-)$, and no $x' > 0$ can solve it (since any right-half-plane root must equal $x_+ \le 0$, contradiction).
  - If $x_- > 0$: $x = x_+ > 0$ satisfies $f_{m_1,b_1}(x_+) = f_{m_2,b_2}(x_+)$, and no $x' \le 0$ can solve it (since any left-half-plane root must equal $x_- > 0$, contradiction).
  Thus the affine intersection `(x, f_{m₁,b₁}(x))` exists and is **strictly unique**.

#### Axiom 3: Non-Degenerate Quadrangle
Four concrete integer points $(0, 0),\; (0, 1),\; (1, 0),\; (1, 2)$ (or `idealSlope 0`, `idealVertical`, `(0, 0)`, `(1, 1)`): pairwise distinct, no three collinear (verified constructively in 1 line per triple via `moultonJoin` + `decide`).

---

### 2.3 Plain-Data Wire Carrier (`Realizations/Moulton.lean`)

Following our **Plain-Data Law** (zero `Prop` fields, zero tactics, `0 noncomputable`, `deriving DecidableEq, Repr, Inhabited`):

```lean
inductive MoultonPoint where
  | affine (x y : Rational)
  | idealSlope (m : Rational)
  | idealVertical
  deriving DecidableEq, Repr, Inhabited

inductive MoultonLine where
  | sloped (m b : Rational)
  | vertical (c : Rational)
  | lineAtInfinity
  deriving DecidableEq, Repr, Inhabited
```

Notice a major structural advantage over homogeneous coordinates: **zero quotienting**. Once the underlying `Rational` coordinates satisfy `isReduced = true`, distinct constructors and distinct reduced fields represent genuinely distinct geometric points and lines—no scaling equivalence classes or leading-coordinate canonicalization are required.

Incidence `moultonIncidentBool : MoultonPoint → MoultonLine → Bool` is a 9-arm pattern match:

| `MoultonPoint` \ `MoultonLine` | `sloped m b` | `vertical c` | `lineAtInfinity` |
| :--- | :---: | :---: | :---: |
| **`affine x y`** | `y == moultonEval m b x` | `x == c` | `false` |
| **`idealSlope m'`** | `m' == m` | `false` | `true` |
| **`idealVertical`** | `false` | `true` | `true` |

At the frozen contract boundary (`Verify/Challenge.lean`, importing zero `Proofs/`):
```lean
abbrev MoultonPointReduced : Type :=
  { p : MoultonPoint // MoultonPoint.isReduced p = true }

abbrev MoultonLineReduced : Type :=
  { l : MoultonLine // MoultonLine.isReduced l = true }

abbrev moultonIncidence : IncidenceStructure where
  Point := MoultonPointReduced
  Line  := MoultonLineReduced
  incident p l := moultonIncidentBool p.val l.val = true
```

In `Proofs/Moulton/`, we certify `moultonIncidenceQ` directly over `ReducedRational` (reusing `LawfulField ReducedRational` and `Proofs/Algebra/RationalOrder.lean`) and transfer both `IsProjectivePlane` and `¬ DesarguesAxiom` onto `moultonIncidence` via a ~20-line `moultonCollineation` using `Proofs.Polarity.collineation_isProjectivePlane` and `Proofs.CollineationTransfer.collineation_desargues`.

---

### 2.4 The Concrete 7-Point Non-Desarguesian Witness (Translation Breakdown)

To refute `DesarguesAxiom moultonIncidence` with minimal arithmetic and maximum geometric legibility, we use **affine Desargues** (parallel perspective rays, $o = \texttt{idealSlope } 0$) comparing an integer triangle in the unbent left half-plane against its exact $+2$ horizontal Euclidean translate straddling $x = 0$:

| Element | Coordinates / Equation in $\mathcal{M}(\mathbb{Q})$ | Role / Bend Status |
| :--- | :--- | :--- |
| **Center $o$** | `idealSlope 0` | Horizontal pencil at infinity (unbent) |
| **Rays $l_a, l_b, l_c$** | $y = 0,\; y = 1,\; y = 2$ | Slopes $m = 0 \ge 0$ (all 3 unbent) |
| **Triangle $T_1$** | $a_1 = (-2, 0),\; b_1 = (-1, 1),\; c_1 = (-2, 2)$ | Entirely in $x < 0$ (unbent) |
| **Triangle $T_2$** | $a_2 = (0, 0),\; b_2 = (1, 1),\; c_2 = (0, 2)$ | $+2$ translate of $T_1$; $b_2$ crosses into $x > 0$ |
| **Sides $a_1 b_1,\; a_2 b_2$** | $y = x + 2,\; y = x$ (both slope $+1$) | Parallel $\implies p = \texttt{idealSlope } 1 \in H_\infty$ |
| **Sides $c_1 a_1,\; c_2 a_2$** | $x = -2,\; x = 0$ (both vertical) | Parallel $\implies r = \texttt{idealVertical} \in H_\infty$ |
| **Sides $b_1 c_1,\; b_2 c_2$** | `sloped (-1) 0` vs. `sloped (-1/2) 2` | **Refracted!** $b_2 c_2$ passes through $(0, 2)$ and $(1, 1)$ via $2(-\frac{1}{2})\cdot 1 + 2 = 1$ |
| **Third meet $q$** | $q = (-4, 4)$ (`affine (-4) 4`) | Solving $-x = -\frac{1}{2}x + 2$ in $x \le 0$ gives **integer affine point $(-4, 4) \notin H_\infty$**! |

#### Why the Proof of `¬ DesarguesAxiom` Is ~35 Lines
1. All distinctness and incidence obligations of `IsPerspectiveFromPoint` on $(a_1, b_1, c_1, a_2, b_2, c_2, o)$ discharge directly via `decide` (plus `unique_join` for non-collinearity of $T_1$ and $T_2$).
2. Assuming `DesarguesAxiom moultonIncidence` yields side-meets $p', q', r'$ and a common axis line $k$.
3. Uniqueness of join (`unique_join`) forces each side pair to equal its explicit Moulton line (`ab1`, `ab2`, `bc1`, `bc2`, `ca1`, `ca2`); uniqueness of meet (`unique_meet`) forces $p' = \texttt{idealSlope } 1$, $q' = \texttt{affine } (-4)\; 4$, and $r' = \texttt{idealVertical}$.
4. Since $p' \ne r'$ both lie on `lineAtInfinity`, `unique_join` forces $k = \texttt{lineAtInfinity}$.
5. Then `incident q' lineAtInfinity` reduces definitionally to `false = true`—contradiction. $\square$

---

## 3. Design Thinking: Rejected Alternatives & Trade-Offs

| Alternative | Why It Is Tempting | Why We Reject It (Standard Violated) |
| :--- | :--- | :--- |
| **1. Bending factor $k = \frac{1}{2}$** (Moulton's original 1902 choice) | Matches the literal 1902 prose formula verbatim. | Introduces denominators of $2$ in every bent slope evaluation; $k = 2$ is isomorphic under reflection $(x, y) \mapsto (-x, y)$ and keeps integer arithmetic cleaner. |
| **2. Representing Moulton points as homogeneous triples `[x:y:z]`** | Reuses `PointCoordinates Rational` directly. | **Conflates affine kink with projective scaling:** Moulton's refraction at $x = 0$ is inherently affine (`x/z > 0`), so homogeneous triples obscure the piecewise geometry and re-introduce unnecessary normalization glue. |
| **3. Non-Desarguesian finite plane of order 9** (Hall / Hughes plane, 91 points) | Finite table checkable by `Spec.FiniteIncidence`. | Requires constructing a 9-element nearfield/quasifield + 91-point tables; Moulton over $\mathbb{Q}$ is conceptually transparent on cold read, exercises `Rational` order (`ADR-012`), and has a 7-point integer witness. |
| **4. Chosen Design:** Plain-data `MoultonPoint`/`MoultonLine`, two monotone warps $\psi$/$\chi$, extrinsic `ReducedRational` proof + `Collineation` transfer | Zero quotienting, zero `Theory/` or `Proofs/Projective/` churn, strictly constructive (`0 Classical.choice`), ~35-line refutation of Desargues. | Requires ~110 lines of constructive order lemmas on `ReducedRational` (`Proofs/Algebra/RationalOrder.lean`)—reusable for all future ordered-geometry work. |

---

## 4. Constructive Order on `ReducedRational` (`Proofs/Algebra/RationalOrder.lean`)

To keep `0 Classical.choice` across all `Proofs/` (especially remembering `ADR-012`'s discovery of `Int.instBEq` and `Int.natCast_ne_zero`), `Proofs/Algebra/RationalOrder.lean` defines:

```lean
def ratLt (a b : ReducedRational) : Prop := a.val.num * (b.val.den : Int) < b.val.num * (a.val.den : Int)
def ratLe (a b : ReducedRational) : Prop := a.val.num * (b.val.den : Int) ≤ b.val.num * (a.val.den : Int)
```

- **Exact reflection to Layer 1c:** `ltBool a.val b.val = true ↔ ratLt a b` and `leBool a.val b.val = true ↔ ratLe a b` (`decide_eq_true_eq`, zero `Classical.choice`!).
- **Constructive order laws** (each 3–8 lines via `Rep` / cross-multiplication and `Int` monotonicity with positive denominators `den > 0`):
  - `ratLt_irrefl`, `ratLt_trans`, `ratLt_trichotomy` (`a < b ∨ a = b ∨ b < a`)
  - `ratLe_iff_lt_or_eq`, `ratNot_lt_iff_le`
  - `ratLt_add_left` / `ratSub_pos_iff` (`0 < b - a ↔ a < b`)
  - `ratMul_pos_of_pos_of_pos`, `ratMul_neg_of_neg_of_pos`, `ratInv_pos_of_pos`, `ratInv_neg_of_neg`
  - `ratTwo_pos : ratLt 0 (1 + 1)`

Every lemma uses pure `Init` `Int` order constructors (`Int.mul_lt_mul_of_pos_right`, `Int.le_total`, `Int.lt_trans`)—audited mechanically by `Verify.AxiomAudit` for `0 Classical.choice`.

---

## 5. Returnability, Ledger Promotion & Generalized DRT Plan

1. **Ledger Fact Card (`Ledger/facts/COORD-002.md`):**
   - Category: `coordinatization` (`status: proved`, bringing the Ledger to 6 kernel-checked cards).
   - Binds `Proofs.Moulton.moultonIncidence_not_desargues` (kernel theorem) and `UnitTests.GeometryCases.moulton_desargues_counterexample` (executable Tier 4 touchstone).
2. **Frozen Public Contract 18 (`Verify/Challenge.lean`):**
   ```lean
   def DesarguesIndependenceContract : Prop :=
     IsProjectivePlane rationalIncidence ∧
     IsProjectivePlane moultonIncidence ∧
     DesarguesAxiom rationalIncidence ∧
     ¬ DesarguesAxiom moultonIncidence
   ```
   - Automatically discovered by `lake exe RealizationsMultiKernel` (`17 → 18` contracts, `15 → 16` comparator `Prop` bindings) across all 6 independent kernels.
3. **5-Tier DFT Test Plan (`UnitTests/`):**
   - **Tier 2 (`UnitTests/Unit/Moulton.lean`):** `#guard` + unit checks on bent/unbent `moultonEval`, `moultonJoin` / `moultonMeet` across all point/line combinations (affine, bent straddling $x = 0$, parallel, vertical, ideal), and the 7-point translation counterexample (`q = (-4, 4)`).
   - **Tier 3a (`UnitTests/Properties/MoultonProps.lean`):** bounded-rational `Plausible` generators (`SampleMoultonPoint`, `SampleMoultonLine`) testing `moultonJoin` incidence & symmetry, `moultonMeet` incidence & symmetry, and `isReduced` closure.
   - **Tier 3b (`UnitTests/Properties/Falsification.lean`):** active `Plausible` falsification showing bent Moulton lines violate Euclidean collinearity (three Moulton-collinear points straddling $x = 0$ with negative slope fail the Euclidean cross-product determinant!) and showing raw `MoultonPoint` admits unreduced rational coordinates.
   - **Tier 4 (`UnitTests/GeometryCases.lean`):** `moulton_desargues_counterexample` touchstone bound to `COORD-002`.

---

## 6. Pre-Flight Standards Rehearsal (Four Legibility Laws & 2D Modularity)

| Standard / Law | Pre-Flight Check for $\mathcal{M}(\mathbb{Q})$ |
| :--- | :--- |
| **Cold-Read Law** | Every new file stays cohesive (`~90–145` lines, strictly `≤ 160` hard ceiling): `Realizations/Moulton.lean`, `Proofs/Algebra/RationalOrder.lean`, `Proofs/Moulton/Plane.lean`, `Proofs/Moulton/NonDesargues.lean`. |
| **Plain-Data Law** | `Realizations/Moulton.lean` has zero `Prop` fields, zero proofs/tactics, `0 noncomputable`, and `deriving DecidableEq, Repr, Inhabited`. |
| **Zero-Magic Law** | `moultonIncidence` is an explicit bundled `IncidenceStructure`; zero new global typeclasses or global `@[simp]` pollution; `Proofs/Moulton/NonDesargues.lean` uses private `import`s for proof helpers. |
| **Returnability-Before-Generality Law** | Isolates exactly one missing syntactic boundary (two-sided independence of `DesarguesAxiom`) without altering `Theory/` or `Proofs/Projective/*`. |
| **2D Modularity & `module` Budgets** | `Realizations/Moulton.lean` depth `2/3`; `Proofs/Moulton/` total depth `≤ 6/10`, intra `≤ 5/9`, public `≤ 4/5`; zero internal barrel imports. |
| **Strict Constructivity & 6-Kernel Replay** | `0 Classical.choice` (`[propext, Quot.sound]`), `0 sorryAx`, auto-discovered as Contract 18 across all 6 independent kernels. |
