---
uri: realizations.ledger/coord-002-moulton-desargues-independence
id: COORD-002
category: coordinatization
title: "Two-Sided Syntactic Independence of Desargues's Axiom via the Rational Moulton Plane ℳ(ℚ)"
target_model: "Realizations.Moulton (Rational)"
status: proved
bindings:
  unit_test: "UnitTests.GeometryCases.moulton_desargues_counterexample"
  theorem: "Proofs.Moulton.moultonIncidence_not_desargues"
references:
  semple_kneebone: "Chapter II, Section 2, pp. 42-48; Moulton (1902), Trans. AMS 3, pp. 192-195"
tags:
  - desargues-theorem
  - non-desarguesian
  - moulton-plane
  - coordinatization
  - syntactic-independence
  - ordered-rationals
---

# COORD-002: Two-Sided Syntactic Independence of Desargues's Axiom via the Rational Moulton Plane $\mathcal{M}(\mathbb{Q})$

## Hot Lookup Table: Non-Desarguesian Affine-Translate Witness

| Coordinate | Element | Moulton Representation | Geometric Role |
|---|---|---|---|
| `:point/O` | Perspectivity Center $o$ | `idealSlope 0` | Horizontal pencil at infinity (unbent) |
| `:point/A1` | Vertex $a_1$ | `affine (-2) 0` | Triangle $T_1$ vertex (left half-plane) |
| `:point/B1` | Vertex $b_1$ | `affine (-1) 1` | Triangle $T_1$ vertex (left half-plane) |
| `:point/C1` | Vertex $c_1$ | `affine (-2) 2` | Triangle $T_1$ vertex (left half-plane) |
| `:point/A2` | Vertex $a_2$ | `affine 0 0` | $+2$ translate of $a_1$ |
| `:point/B2` | Vertex $b_2$ | `affine 1 1` | $+2$ translate of $b_1$ (right half-plane $x > 0$) |
| `:point/C2` | Vertex $c_2$ | `affine 0 2` | $+2$ translate of $c_1$ |
| `:line/ab1` | Side $a_1 b_1$ | `sloped 1 2` | Unbent ($m = 1 \ge 0$) |
| `:line/ab2` | Side $a_2 b_2$ | `sloped 1 0` | Parallel to $a_1 b_1$ $\implies p = \texttt{idealSlope } 1 \in H_\infty$ |
| `:line/ca1` | Side $c_1 a_1$ | `vertical (-2)` | Vertical |
| `:line/ca2` | Side $c_2 a_2$ | `vertical 0` | Parallel to $c_1 a_1$ $\implies r = \texttt{idealVertical} \in H_\infty$ |
| `:line/bc1` | Side $b_1 c_1$ | `sloped (-1) 0` | $y = -x$ in $x \le 0$ |
| `:line/bc2` | Side $b_2 c_2$ | `sloped (-1/2) 2` | **Refracted** in $x > 0$ ($2(-\frac{1}{2})\cdot 1 + 2 = 1$) |
| `:point/Q` | Refracted Meet $b_1 c_1 \cap b_2 c_2$ | `affine (-4) 4` | Ordinary affine point $(-4, 4) \notin H_\infty$ |

---

<!-- :fact/coord-002 | COORD-002 | (refutes :desargues-moulton) -->
## 1. Synthetic Context & Historical Expectation

In projective plane geometry, Desargues's theorem is **not** a consequence of the planar incidence axioms alone (unlike in 3-space). Hilbert (1899) and Moulton (1902) proved syntactic independence by constructing projective planes in which all three planar axioms hold while Desargues fails. Because `Theory.Incidence.IsProjectivePlane` is strictly open-world, `Theory.Desargues.DesarguesAxiom` is kept additive so both Desarguesian ($\mathbb{P}^2(\mathbb{Q})$) and non-Desarguesian ($\mathcal{M}(\mathbb{Q})$) models remain admissible.

---

<!-- :fact/derivation | COORD-002-DERIVE | (proves :moulton-non-desarguesian) -->
## 2. Realization Fact & Algebraic Derivation

In the Rational Moulton Plane $\mathcal{M}(\mathbb{Q})$ with refraction factor $k = 2$ for negative slopes in $x > 0$, lines of slope $m < 0$ follow $y = 2mx + b$ on $x > 0$ and $y = mx + b$ on $x \le 0$.

Take $T_1 = \{(-2, 0), (-1, 1), (-2, 2)\}$ and its exact $+2$ horizontal Euclidean translate $T_2 = \{(0, 0), (1, 1), (0, 2)\}$, perspective from $o = \texttt{idealSlope } 0$ along horizontal lines $y = 0, 1, 2$:
1. $a_1 b_1 : y = x + 2$ and $a_2 b_2 : y = x$ are parallel $\implies p = \texttt{idealSlope } 1 \in H_\infty$.
2. $c_1 a_1 : x = -2$ and $c_2 a_2 : x = 0$ are parallel $\implies r = \texttt{idealVertical} \in H_\infty$.
3. $b_1 c_1$ has Moulton slope $-1$ ($y = -x$), whereas $b_2 c_2$ crosses into $x > 0$ and has Moulton slope $-\frac{1}{2}$ ($2(-\frac{1}{2})\cdot 1 + 2 = 1$). Solving $-x = -\frac{1}{2}x + 2$ in $x \le 0$ gives the ordinary affine point $q = (-4, 4) \notin H_\infty$.

Because $p \ne r$ uniquely determine $H_\infty$ (`lineAtInfinity`) and $q \notin H_\infty$, the three side-intersections $(p, q, r)$ are not collinear.

---

## 3. Verification & Promotion Trace

* **Model:** `Realizations.Moulton (Rational)`
* **Active Unit Test:** `UnitTests.GeometryCases.moulton_desargues_counterexample` (plus Tier 2/3 bounded-rational `Plausible` & falsification suites in `UnitTests/Unit/Moulton.lean` and `UnitTests/Properties/MoultonProps.lean`).
* **Status:** `proved`
* **Verified Theorem:** `Proofs.Moulton.moultonIncidence_not_desargues` (kernel-audited, `0 Classical.choice`, zero `sorryAx`).
