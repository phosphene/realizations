---
uri: realizations.ledger/char-002-fano-diagonal-non-collinearity-f3
id: CHAR-002
category: characteristic
title: "Characteristic 3 Complete Quadrangle Diagonal Non-Collinearity"
target_model: "Realizations.ProjectivePlane (FiniteFields.F3)"
status: proved
bindings:
  unit_test: "UnitTests.GeometryCases.f3_diagonal_non_collinearity"
  theorem: "Proofs.Characteristics.fano_axiom_true_f3"
references:
  semple_kneebone: "Chapter II, Section 1, p. 41; Chapter IV, Section 5, p. 92"
tags:
  - fano-axiom
  - characteristic-3
  - complete-quadrangle
  - diagonal-points
  - non-collinearity
---

# CHAR-002: Characteristic 3 Complete Quadrangle Diagonal Non-Collinearity

## Hot Lookup Table: Configuration Elements

| Coordinate | Element | Homogeneous Triad | Line Equation / Def |
|---|---|---|---|
| `:point/A` | Vertex $A$ | `[1 : 0 : 0]` | Standard basis vector $e_1$ |
| `:point/B` | Vertex $B$ | `[0 : 1 : 0]` | Standard basis vector $e_2$ |
| `:point/C` | Vertex $C$ | `[0 : 0 : 1]` | Standard basis vector $e_3$ |
| `:point/D` | Vertex $D$ | `[1 : 1 : 1]` | Unit point vector $\sum e_i$ |
| `:line/AB` | Side $AB$ | `[0 : 0 : 1]` | $z = 0$ |
| `:line/CD` | Side $CD$ | `[2 : 1 : 0]` | $2x + y = 0$ (equiv. $y - x = 0$) |
| `:line/AC` | Side $AC$ | `[0 : 1 : 0]` | $y = 0$ |
| `:line/BD` | Side $BD$ | `[1 : 0 : 2]` | $x + 2z = 0$ (equiv. $x - z = 0$) |
| `:line/AD` | Side $AD$ | `[0 : 2 : 1]` | $2y + z = 0$ (equiv. $z - y = 0$) |
| `:line/BC` | Side $BC$ | `[1 : 0 : 0]` | $x = 0$ |
| `:point/P` | Diagonal $P = AB \cap CD$ | `[2 : 2 : 0]` | Meet of opposite sides $AB, CD$ (equiv. `[1 : 1 : 0]`) |
| `:point/Q` | Diagonal $Q = AC \cap BD$ | `[1 : 0 : 1]` | Meet of opposite sides $AC, BD$ |
| `:point/R` | Diagonal $R = AD \cap BC$ | `[0 : 1 : 1]` | Meet of opposite sides $AD, BC$ |

---

<!-- :fact/char-002 | CHAR-002 | (witness :quadrangle-f3) -->
## 1. Synthetic Context & Historical Expectation

In classical synthetic projective geometry (Semple & Kneebone §2.1), a complete quadrangle consists of four coplanar points $A, B, C, D$, no three of which are collinear. The four vertices determine six sides, intersecting in three diagonal points:
$$P = AB \cap CD, \quad Q = AC \cap BD, \quad R = AD \cap BC$$

**Fano's Axiom** asserts that the diagonal points $P, Q, R$ are **never collinear**. In synthetic geometry, this axiom distinguishes spaces of odd or zero characteristic from those of characteristic 2 (where $P, Q, R$ are always collinear, as formalized in `CHAR-001`).

---

<!-- :fact/derivation | CHAR-002-DERIVE | (proves :diagonal-non-collinearity-char3) -->
## 2. Realization Fact & Algebraic Derivation

In the realization $\mathbb{P}^2(\mathbb{F}_3)$, Fano's synthetic axiom is **satisfied**.

Let $A = [1:0:0]$, $B = [0:1:0]$, $C = [0:0:1]$, and $D = [1:1:1]$ in $\mathbb{F}_3$.
Calculating the diagonal points algebraically via cross-products:
1. $P = AB \cap CD$:
   * $AB = [1:0:0] \times [0:1:0] = [0:0:1]$.
   * $CD = [0:0:1] \times [1:1:1] = [-1:1:0] = [2:1:0]$.
   * $P = [0:0:1] \times [2:1:0] = [-1:2:0] = [2:2:0]$ (normalized: $[1:1:0]$).
2. $Q = AC \cap BD$:
   * $AC = [1:0:0] \times [0:0:1] = [0:-1:0] = [0:2:0]$.
   * $BD = [0:1:0] \times [1:1:1] = [1:0:-1] = [1:0:2]$.
   * $Q = [0:2:0] \times [1:0:2] = [4:0:-2] = [1:0:1]$.
3. $R = AD \cap BC$:
   * $AD = [1:0:0] \times [1:1:1] = [0:-1:1] = [0:2:1]$.
   * $BC = [0:1:0] \times [0:0:1] = [1:0:0]$.
   * $R = [0:2:1] \times [1:0:0] = [0:1:-2] = [0:1:1]$.

Testing the collinearity of $P, Q, R$ in $\mathbb{F}_3$:
$$\det \begin{pmatrix} 2 & 2 & 0 \\ 1 & 0 & 1 \\ 0 & 1 & 1 \end{pmatrix} = 2(0 - 1) - 2(1 - 0) + 0 = -4 \equiv 2 \not\equiv 0 \pmod 3$$

Because the determinant is $2 \neq 0$ in $\mathbb{F}_3$, the points $P, Q, R$ are **not collinear**.

This proves that $\mathbb{P}^2(\mathbb{F}_3)$ satisfies Fano's axiom, contrasting directly with $\mathbb{P}^2(\mathbb{F}_2)$ where Fano's axiom fails. This empirical divergence justifies the Open-World Assumption in `Theory/Incidence.lean`, where Fano's property must remain an unassumed configuration choice.

---

## 3. Verification & Promotion Trace

* **Model:** `Realizations.ProjectivePlane (FiniteFields.F3)`
* **Active Unit Test:** `UnitTests.GeometryCases.f3_diagonal_non_collinearity` (verified in `RealizationsUnitTests`).
* **Status:** `proved`
* **Verified Theorem:** `Proofs.Characteristics.fano_axiom_true_f3` (universal over all quadrangles in ℙ²(𝔽₃), kernel-audited, zero `sorryAx`).
