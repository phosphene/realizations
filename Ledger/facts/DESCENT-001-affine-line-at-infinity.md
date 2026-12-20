---
uri: realizations.ledger/descent-001-affine-line-at-infinity
id: DESCENT-001
category: hierarchy_descent
title: "Projective to Affine Descent via Distinguished Line at Infinity"
target_model: "Realizations.AffineChart (FiniteFields.F2)"
status: proved
bindings:
  unit_test: "UnitTests.GeometryCases.affine_descent_parallelism_fano"
  theorem: "Proofs.F2AffineDescent.f2_affine_parallel_witness"
references:
  semple_kneebone: "Chapter I, Section 2, pp. 6-11; Chapter II, Section 2, p. 45"
tags:
  - affine-descent
  - line-at-infinity
  - parallelism
  - fano-plane
  - ideal-elements
---

# DESCENT-001: Projective to Affine Descent via Distinguished Line at Infinity

## Hot Lookup Table: Configuration Elements

| Coordinate | Element | Representation in $\mathbb{P}^2$ | Affine Representation $(X, Y)$ / Status |
|---|---|---|---|
| `:line/H_inf` | Line at Infinity $H_\infty$ | `[0 : 0 : 1]` | Ideal boundary $z = 0$ |
| `:point/A0` | Affine Origin | `[0 : 0 : 1]` | $(0, 0)$ |
| `:point/A1` | Affine Point 1 | `[1 : 0 : 1]` | $(1, 0)$ |
| `:point/A2` | Affine Point 2 | `[0 : 1 : 1]` | $(0, 1)$ |
| `:point/A3` | Affine Point 3 | `[1 : 1 : 1]` | $(1, 1)$ |
| `:point/I1` | Ideal Point 1 | `[1 : 0 : 0]` | Horizontal direction (meets $y = 0, y = 1$) |
| `:point/I2` | Ideal Point 2 | `[0 : 1 : 0]` | Vertical direction (meets $x = 0, x = 1$) |
| `:point/I3` | Ideal Point 3 | `[1 : 1 : 0]` | Diagonal direction (meets $x+y=0, x+y=1$) |

---

<!-- :fact/descent-001 | DESCENT-001 | (witness :affine-descent-fano) -->
## 1. Synthetic Context & Historical Expectation

In Euclidean and affine geometry, coplanar lines exhibit a fundamental case bifurcation: two lines either intersect at an ordinary point or are parallel. Playfair's axiom asserts that through any point not on a line, there exists a unique parallel line.

Semple and Kneebone show that this case split is resolved projectively by the "simple artifice of introducing the line at infinity":
1. Parallelism is not a primitive relation; it is defined as incidence at a common point lying on a distinguished line $H_\infty$.
2. The affine plane $\mathbb{A}^2$ is obtained by removing $H_\infty$ from $\mathbb{P}^2$:
   $$\mathbb{A}^2 \triangleq \mathbb{P}^2 \setminus H_\infty$$
3. Two affine lines $\ell_1, \ell_2$ are parallel ($\ell_1 \parallel \ell_2$) if and only if their projective extensions meet at a point on $H_\infty$.

---

<!-- :fact/derivation | DESCENT-001-DERIVE | (proves :affine-partition-fano) -->
## 2. Realization Fact & Algebraic Derivation

In the realization $\mathbb{P}^2(\mathbb{F}_2)$, there are exactly 7 points and 7 lines. Distinguishing $H_\infty = [0 : 0 : 1]$ ($z = 0$) partitions the plane into:
* **Ideal elements on $H_\infty$:** Exactly $2 + 1 = 3$ points satisfy $z = 0$:
  $$I_1 = [1 : 0 : 0], \quad I_2 = [0 : 1 : 0], \quad I_3 = [1 : 1 : 0]$$
* **Ordinary affine points:** Exactly $7 - 3 = 4$ points satisfy $z = 1$, with Cartesian coordinates $(X = x/z, Y = y/z)$:
  $$A_0 = (0, 0), \quad A_1 = (1, 0), \quad A_2 = (0, 1), \quad A_3 = (1, 1)$$
* **Affine lines:** Exactly $7 - 1 = 6$ lines are distinct from $H_\infty$. Each affine line contains exactly 2 ordinary affine points and 1 ideal point on $H_\infty$.

The 6 affine lines partition into three parallel classes of 2 lines each, corresponding bijectively to the 3 ideal points on $H_\infty$:

1. **Pencil through $I_1 = [1 : 0 : 0]$ ($Y$-constant lines):**
   * $\ell_1 = [0 : 1 : 0]$ ($y = 0$): contains $A_0(0,0), A_1(1,0)$ and $I_1$.
   * $\ell_2 = [0 : 1 : 1]$ ($y + z = 0 \iff Y = 1$): contains $A_2(0,1), A_3(1,1)$ and $I_1$.
   * $\ell_1 \cap \ell_2 = [1 : 0 : 0] = I_1 \in H_\infty$.
2. **Pencil through $I_2 = [0 : 1 : 0]$ ($X$-constant lines):**
   * $\ell_3 = [1 : 0 : 0]$ ($x = 0$): contains $A_0(0,0), A_2(0,1)$ and $I_2$.
   * $\ell_4 = [1 : 0 : 1]$ ($x + z = 0 \iff X = 1$): contains $A_1(1,0), A_3(1,1)$ and $I_2$.
   * $\ell_3 \cap \ell_4 = [0 : 1 : 0] = I_2 \in H_\infty$.
3. **Pencil through $I_3 = [1 : 1 : 0]$ (Diagonal lines):**
   * $\ell_5 = [1 : 1 : 0]$ ($x + y = 0 \iff X + Y = 0$): contains $A_0(0,0), A_3(1,1)$ and $I_3$.
   * $\ell_6 = [1 : 1 : 1]$ ($x + y + z = 0 \iff X + Y = 1$): contains $A_1(1,0), A_2(0,1)$ and $I_3$.
   * $\ell_5 \cap \ell_6 = [1 : 1 : 0] = I_3 \in H_\infty$.

Every affine line has exactly one parallel partner. No two parallel lines meet in the affine chart ($z \neq 0$), but their projective meet unconditionally exists and lies on $H_\infty$.

---

## 3. Verification & Promotion Trace

* **Model:** `Realizations.AffineChart (FiniteFields.F2)`
* **Active Unit Test:** `UnitTests.GeometryCases.affine_descent_parallelism_fano` (verified in `RealizationsUnitTests`).
* **Status:** `proved`
* **Verified Theorem:** `Proofs.F2AffineDescent.f2_affine_parallel_witness` (applying synthetic `Proofs.AffineDescent.parallel_disjoint_or_eq`, kernel-audited, zero `sorryAx`).
