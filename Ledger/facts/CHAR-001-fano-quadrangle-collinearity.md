---
uri: realizations.ledger/char-001-fano-quadrangle-collinearity
id: CHAR-001
category: characteristic
title: "Characteristic 2 Complete Quadrangle Diagonal Collinearity"
target_model: "Realizations.ProjectivePlane (FiniteFields.F2)"
status: proved
bindings:
  unit_test: "UnitTests.GeometryCases.fano_diagonal_collinearity"
  theorem: "Proofs.Characteristics.fano_axiom_false_f2"
references:
  semple_kneebone: "Chapter II, Section 1, p. 41; Chapter IV, Section 5, p. 92"
tags:
  - fano-plane
  - characteristic-2
  - complete-quadrangle
  - diagonal-points
---

# CHAR-001: Characteristic 2 Complete Quadrangle Diagonal Collinearity

## Hot Lookup Table: Configuration Elements

| Coordinate | Element | Homogeneous Triad | Line Equation / Def |
|---|---|---|---|
| `:point/A` | Vertex $A$ | `[1 : 0 : 0]` | Standard basis vector $e_1$ |
| `:point/B` | Vertex $B$ | `[0 : 1 : 0]` | Standard basis vector $e_2$ |
| `:point/C` | Vertex $C$ | `[0 : 0 : 1]` | Standard basis vector $e_3$ |
| `:point/D` | Vertex $D$ | `[1 : 1 : 1]` | Unit point vector $\sum e_i$ |
| `:line/AB` | Side $AB$ | `[0 : 0 : 1]` | $z = 0$ |
| `:line/CD` | Side $CD$ | `[1 : 1 : 0]` | $x + y = 0$ |
| `:line/AC` | Side $AC$ | `[0 : 1 : 0]` | $y = 0$ |
| `:line/BD` | Side $BD$ | `[1 : 0 : 1]` | $x + z = 0$ |
| `:line/AD` | Side $AD` | `[0 : 1 : 1]` | $y + z = 0$ |
| `:line/BC` | Side $BC$ | `[1 : 0 : 0]` | $x = 0$ |
| `:point/P` | Diagonal $P = AB \cap CD$ | `[1 : 1 : 0]` | Meet of opposite sides $AB, CD$ |
| `:point/Q` | Diagonal $Q = AC \cap BD$ | `[1 : 0 : 1]` | Meet of opposite sides $AC, BD$ |
| `:point/R` | Diagonal $R = AD \cap BC$ | `[0 : 1 : 1]` | Meet of opposite sides $AD, BC$ |
| `:line/diag` | Diagonal Line | `[1 : 1 : 1]` | $x + y + z = 0$ |

---

<!-- :fact/char-001 | CHAR-001 | (witness :quadrangle-fano) -->
## 1. Synthetic Context & Historical Expectation

In classical synthetic projective geometry (following von Staudt and Fano), a complete quadrangle consists of four coplanar points $A, B, C, D$, no three of which are collinear. The four vertices determine six sides, which intersect in pairs of opposite sides to yield three diagonal points:
$$P = AB \cap CD, \quad Q = AC \cap BD, \quad R = AD \cap BC$$

**Fano's Axiom** states:
$$\text{The three diagonal points } P, Q, R \text{ of any complete quadrangle are never collinear.}$$

This synthetic axiom is necessary and sufficient to prevent the harmonic conjugate of a point from coinciding with the point itself, and it is a prerequisite for coordinatization over any field of characteristic $\neq 2$.

---

<!-- :fact/derivation | CHAR-001-DERIVE | (proves :diagonal-collinearity-char2) -->
## 2. Realization Fact & Algebraic Derivation

In the realization $\mathbb{P}^2(\mathbb{F}_2)$ (the Fano plane), Fano's synthetic axiom fails unconditionally for every complete quadrangle.

Let $A = [1:0:0]$, $B = [0:1:0]$, $C = [0:0:1]$, and $D = [1:1:1]$. No three of these points are collinear since every pairwise cross product is distinct from the third point.

Calculating the diagonal points algebraically:
1. $P = AB \cap CD$:
   * $AB = [1:0:0] \times [0:1:0] = [0:0:1]$.
   * $CD = [0:0:1] \times [1:1:1] = [1:1:0]$.
   * $P = [0:0:1] \times [1:1:0] = [1:1:0]$.
2. $Q = AC \cap BD$:
   * $AC = [1:0:0] \times [0:0:1] = [0:1:0]$.
   * $BD = [0:1:0] \times [1:1:1] = [1:0:1]$.
   * $Q = [0:1:0] \times [1:0:1] = [1:0:1]$.
3. $R = AD \cap BC$:
   * $AD = [1:0:0] \times [1:1:1] = [0:1:1]$.
   * $BC = [0:1:0] \times [0:0:1] = [1:0:0]$.
   * $R = [0:1:1] \times [1:0:0] = [0:1:1]$.

Testing the collinearity of $P, Q, R$:
$$\det \begin{pmatrix} 1 & 1 & 0 \\ 1 & 0 & 1 \\ 0 & 1 & 1 \end{pmatrix} = 1(0 - 1) - 1(1 - 0) + 0 = -2 \equiv 0 \pmod 2$$

Equivalently, all three points satisfy the linear form of the line $\ell_{\text{diag}} = [1 : 1 : 1]$ ($x + y + z = 0$):
$$P : 1 + 1 + 0 = 0 \pmod 2$$
$$Q : 1 + 0 + 1 = 0 \pmod 2$$
$$R : 0 + 1 + 1 = 0 \pmod 2$$

Hence $P, Q, R$ are incident with line $[1:1:1]$, refuting Fano's axiom in characteristic 2.

---

## 3. Verification & Promotion Trace

* **Model:** `Realizations.ProjectivePlane (FiniteFields.F2)`
* **Active Unit Test:** `UnitTests.GeometryCases.fano_diagonal_collinearity` (verified in `RealizationsUnitTests`).
* **Status:** `proved`
* **Verified Theorem:** `Proofs.Characteristics.fano_axiom_false_f2` (kernel-audited, zero `sorryAx`).
