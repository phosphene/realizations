---
uri: realizations.ledger/coord-001-pappus-hexagon-f3
id: COORD-001
category: coordinatization
title: "Pappus Hexagon Collinearity in Commutative Field Plane P²(F₃)"
target_model: "Realizations.ProjectivePlane (FiniteFields.F3)"
status: proved
bindings:
  unit_test: "UnitTests.GeometryCases.pappus_f3_witness"
  theorem: "Proofs.Coordinatization.pappus_f3_witness"
references:
  semple_kneebone: "Chapter II, Section 3, pp. 48-52; Chapter IV, Section 3"
tags:
  - pappus-theorem
  - coordinatization
  - commutativity
  - f3-plane
  - configurations
---

# COORD-001: Pappus Hexagon Collinearity in Commutative Field Plane $\mathbb{P}^2(\mathbb{F}_3)$

## Hot Lookup Table: Configuration Elements

| Coordinate | Element | Homogeneous Triad | Algebraic Role |
|---|---|---|---|
| `:line/l` | Carrier line $\ell$ | `[0 : 1 : 0]` | $y = 0$ |
| `:line/m` | Carrier line $m$ | `[1 : 0 : 0]` | $x = 0$ |
| `:point/A1` | Point $A_1 \in \ell \setminus m$ | `[1 : 0 : 0]` | First triple vertex 1 |
| `:point/A2` | Point $A_2 \in \ell \setminus m$ | `[1 : 0 : 1]` | First triple vertex 2 |
| `:point/A3` | Point $A_3 \in \ell \setminus m$ | `[1 : 0 : 2]` | First triple vertex 3 |
| `:point/B1` | Point $B_1 \in m \setminus \ell$ | `[0 : 1 : 0]` | Second triple vertex 1 |
| `:point/B2` | Point $B_2 \in m \setminus \ell$ | `[0 : 1 : 1]` | Second triple vertex 2 |
| `:point/B3` | Point $B_3 \in m \setminus \ell$ | `[0 : 1 : 2]` | Second triple vertex 3 |
| `:point/P` | Cross-meet $A_1 B_2 \cap A_2 B_1$ | `[1 : 1 : 1]` | First Pappus point |
| `:point/Q` | Cross-meet $A_1 B_3 \cap A_3 B_1$ | `[1 : 1 : 2]` | Second Pappus point |
| `:point/R` | Cross-meet $A_2 B_3 \cap A_3 B_2$ | `[1 : 1 : 0]` | Third Pappus point |
| `:line/axis` | Pappus Line | `[1 : 2 : 0]` | $x + 2y = 0$ (equiv. $x = y$) |

---

<!-- :fact/coord-001 | COORD-001 | (witness :pappus-f3) -->
## 1. Synthetic Context & Historical Expectation

In Hilbert's and Semple & Kneebone's coordinatization hierarchy:
* **Desargues's Axiom** characterizes projective planes coordinatizable over a (possibly non-commutative) division ring $D$.
* **Pappus's Hexagon Axiom** strictly strengthens Desargues (Hessenberg's theorem) and holds if and only if the coordinatizing ring is a **commutative field** $K$.

Because `Theory.Incidence.ProjectivePlane` remains open-world, `Theory.Pappus.PappusAxiom` is formulated as an additive configuration predicate.

---

<!-- :fact/derivation | COORD-001-DERIVE | (proves :pappus-hexagon-f3) -->
## 2. Realization Fact & Algebraic Derivation

Over the commutative Galois field $\mathbb{F}_3$, place three distinct points $A_1=[1:0:0]$, $A_2=[1:0:1]$, $A_3=[1:0:2]$ on $\ell: y = 0$ and three distinct points $B_1=[0:1:0]$, $B_2=[0:1:1]$, $B_3=[0:1:2]$ on $m: x = 0$ (all disjoint from $\ell \cap m = [0:0:1]$).

Computing the six cross-joins and three cross-meets in $\mathbb{P}^2(\mathbb{F}_3)$:
1. $A_1 B_2 = [0:1:2]$, $A_2 B_1 = [1:0:2]$ $\implies$ $P = A_1 B_2 \cap A_2 B_1 = [1:1:1]$.
2. $A_1 B_3 = [0:1:1]$, $A_3 B_1 = [1:0:1]$ $\implies$ $Q = A_1 B_3 \cap A_3 B_1 = [1:1:2]$.
3. $A_2 B_3 = [1:2:2]$, $A_3 B_2 = [1:2:1]$ $\implies$ $R = A_2 B_3 \cap A_3 B_2 = [1:1:0]$.

All three cross-meets satisfy $x + 2y = 0$ (`[1:2:0]`):
$$P : 1 + 2(1) = 0, \quad Q : 1 + 2(1) = 0, \quad R : 1 + 2(1) = 0 \pmod 3.$$
Hence $P, Q, R$ are collinear on the Pappus line $[1:2:0]$.

---

## 3. Verification & Promotion Trace

* **Model:** `Realizations.ProjectivePlane (FiniteFields.F3)`
* **Active Unit Test:** `UnitTests.GeometryCases.pappus_f3_witness` (plus zero-discard `Plausible` tests in `UnitTests.Properties.ConfigurationProps`).
* **Status:** `proved`
* **Verified Theorem:** `Proofs.Coordinatization.pappus_f3_witness` (kernel-audited, zero `sorryAx`).
