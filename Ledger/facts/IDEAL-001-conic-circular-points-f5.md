---
uri: realizations.ledger/ideal-001-conic-circular-points-f5
id: IDEAL-001
category: ideal_element
title: "Unit Conic Circular Points at Infinity and Line-Conic Trichotomy in P²(F₅)"
target_model: "Realizations.Conic (FiniteFields.F5)"
status: proved
bindings:
  unit_test: "UnitTests.GeometryCases.conic_ideal_trichotomy_f5"
  theorem: "Proofs.IdealConic.conic_ideal_trichotomy_f5"
references:
  semple_kneebone: "Chapter I, Section 3, pp. 11-16; Chapter II, Section 4"
tags:
  - ideal-elements
  - circular-points
  - conic
  - trichotomy
  - f5-plane
---

# IDEAL-001: Unit Conic Circular Points at Infinity and Line-Conic Trichotomy in $\mathbb{P}^2(\mathbb{F}_5)$

## Hot Lookup Table: Configuration Elements

| Coordinate | Element | Homogeneous Triad | Algebraic Role |
|---|---|---|---|
| `:conic/C` | Unit Conic $C$ | $x^2 + y^2 - z^2 = 0$ | 6 canonical points in $\mathbb{P}^2(\mathbb{F}_5)$ |
| `:point/I` | Circular Point $I$ | `[1 : 2 : 0]` | Ideal conic point ($1^2 + 2^2 = 5 \equiv 0$, $z = 0$) |
| `:point/J` | Circular Point $J$ | `[1 : 3 : 0]` | Ideal conic point ($1^2 + 3^2 = 10 \equiv 0$, $z = 0$) |
| `:line/secant` | Line at Infinity $H_\infty$ | `[0 : 0 : 1]` | Secant: meets $C$ in 2 ideal points ($I, J$) |
| `:line/tangent` | Tangent at $[1:0:1]$ | `[1 : 0 : 4]` | Tangent ($x - z = 0$): meets $C$ in 1 point ($[1:0:1]$) |
| `:line/exterior` | Exterior Line | `[0 : 1 : 2]` | Exterior ($y + 2z = 0$): meets $C$ in 0 $\mathbb{F}_5$-points |

---

<!-- :fact/ideal-001 | IDEAL-001 | (witness :conic-circular-f5) -->
## 1. Synthetic Context & Historical Expectation

In Semple & Kneebone's Projective Hierarchy (Chapter I), Euclidean geometry is recovered projectively from $\mathbb{P}^2$ by distinguishing the **line at infinity** $H_\infty : z = 0$ together with the **circular points at infinity** $I = [1 : i : 0]$ and $J = [1 : -i : 0]$ lying on every circle $x^2 + y^2 - r^2 z^2 = 0$.

Furthermore, relative to a non-degenerate conic $C$ in $\mathbb{P}^2(\mathbb{F}_q)$ ($q$ odd), the $q^2 + q + 1$ lines of the plane partition uniformly—without limits or metric case-splits—into:
* $q + 1$ **tangent** lines (1 meet),
* $\frac{q(q + 1)}{2}$ **secant** lines (2 meets),
* $\frac{q(q - 1)}{2}$ **exterior** lines (0 rational meets, corresponding to conjugate extension points).

---

<!-- :fact/derivation | IDEAL-001-DERIVE | (proves :conic-trichotomy-f5) -->
## 2. Realization Fact & Algebraic Derivation

In $\mathbb{F}_5$, $-1 \equiv 4 = 2^2 = 3^2 \pmod 5$, so $\sqrt{-1} = \pm 2 \in \mathbb{F}_5$ exists natively inside the finite field!

For the homogeneous unit conic $C : x^2 + y^2 - z^2 = 0$ in $\mathbb{P}^2(\mathbb{F}_5)$:
1. **Six points on $C$:** Four ordinary affine points $[1:0:1], [4:0:1], [0:1:1], [0:4:1]$ plus the **two ideal circular points** $I = [1:2:0]$ and $J = [1:3:0]$ on $H_\infty : z = 0$.
2. **Secant ($H_\infty = [0:0:1]$):** Meets $C$ at exactly 2 points: $\{I, J\}$.
3. **Tangent ($[1:0:4]$, i.e., $x = z$):** Substituting into $x^2 + y^2 - z^2 = 0$ yields $y^2 = 0 \implies y = 0$, giving the unique coincident intersection $[1:0:1]$.
4. **Exterior ($[0:1:2]$, i.e., $y = 3z$):** Substituting yields $x^2 + 9z^2 - z^2 = x^2 + 3z^2 = 0 \implies x^2 = 2z^2$. Since $2$ is a quadratic non-residue mod $5$, there are 0 solutions in $\mathbb{P}^2(\mathbb{F}_5)$.
5. **Exact partition of all 31 lines:** $6$ tangents $+ 15$ secants $+ 10$ exterior $= 31$.

---

## 3. Verification & Promotion Trace

* **Model:** `Realizations.Conic (FiniteFields.F5)`
* **Active Unit Test:** `UnitTests.GeometryCases.conic_ideal_trichotomy_f5` (plus `UnitTests.Unit.Configurations` and `UnitTests.Properties.ConfigurationProps`).
* **Status:** `proved`
* **Verified Theorem:** `Proofs.IdealConic.conic_ideal_trichotomy_f5` (kernel-audited, zero `sorryAx`).
