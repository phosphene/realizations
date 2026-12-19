---
uri: realizations.docs/theory-plan
title: "Synthetic Theory Implementation Plan (`Theory/`)"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: living
updated: 2026-12-19
tags:
  - theory
  - plan
  - incidence
  - duality
  - hierarchy
  - synthetic-geometry
---

# Synthetic Theory Implementation Plan (`Theory/`)

> This document captures the chunked implementation roadmap for stepping into `Theory/` while preserving context budget, mathematical modularity, and strict adherence to Phosphene Lean 4 standards.

---

## 1. Context & Architectural Mandate

In the AWS Cedar VGD paradigm and Semple & Kneebone's geometric foundations, the synthetic theory provides the coordinate-free, axiomatic specification of geometric space. 

Having established and tested our concrete realizations (`Realizations/`) and returnability gate (`UnitTests/`), we now implement `Theory/` in three small, hermetic chunks:

```text
                        THEORY/ CHUNKED ROADMAP
                                   │
       ┌───────────────────────────┼───────────────────────────┐
       ▼                           ▼                           ▼
  Chunk 1:                    Chunk 2:                    Chunk 3:
  Theory/Incidence.lean       Theory/Duality.lean         Theory/Hierarchy.lean
  ─────────────────────       ───────────────────         ─────────────────────
  • Point & Line types        • Dual plane swap:          • ProjectiveLayer tag
  • incident relation           Point' = Line,              (projective, affine,
  • Core 3 Postulates           Line' = Point               euclidean)
    (Join, Meet, Frame)       • Duality transfer          • Affine descent via
  • Derived collinearity        signature                   distinguished ideal
    and concurrence                                         line H_∞
```

---

## 2. Chunk Breakdown

### Chunk 1: `Theory/Incidence.lean` (Minimal Synthetic Interface)
* **Namespace:** `Theory.Incidence`
* **Scope:**
  1. Declare coordinate-free `Point : Type` and `Line : Type` as uninterpreted types or typeclass parameters.
  2. Declare `incident : Point → Line → Prop` as the sole primitive relation.
  3. Formulate derived relational predicates:
     * `collinear (p q r : Point) : Prop`
     * `concurrent (ℓ₁ ℓ₂ ℓ₃ : Line) : Prop`
  4. State the three core incidence postulates:
     * **Axiom 1 (Unique Join):** Any two distinct points lie on a unique line.
     * **Axiom 2 (Unique Meet):** Any two distinct lines intersect at a unique point.
     * **Axiom 3 (Non-Degenerate Frame):** There exist four points, no three of which are collinear.
* **Strict Invariant:** Zero coordinates, zero field types, zero tactics/proofs.

### Chunk 2: `Theory/Duality.lean` (Syntactic Duality)
* **Namespace:** `Theory.Duality`
* **Scope:**
  1. Define `DualPlane (Point Line : Type) : (Type × Type) := (Line, Point)`.
  2. Define dual incidence: `incident_dual ℓ p := incident p ℓ`.
  3. State the duality transfer signature: swapping `Point` and `Line` preserves the projective plane structure (with Axiom 1 dualizing to Axiom 2 and complete quadrangles dualizing to complete quadrilaterals).

### Chunk 3: `Theory/Hierarchy.lean` (Hierarchy Layer Skeleton)
* **Namespace:** `Theory.Hierarchy`
* **Scope:**
  1. Define `inductive ProjectiveLayer | projective | affine | euclidean deriving DecidableEq, Repr, Inhabited`.
  2. Define `structure AffinePlaneFromProjective` parameterizing a projective plane by a distinguished line $H_\infty$ (`idealLine : Line`).
  3. Define `AffinePoint` as the subtype $\{ p : \text{Point} // \neg \text{incident } p \, H_\infty \}$ and `AffineLine` as $\{ \ell : \text{Line} // \ell \neq H_\infty \}$.
  4. Define parallelism projectively: two affine lines are parallel iff their projective extensions intersect on $H_\infty$.

---

## 3. Light Returnability Check Invariants

Following the completion of these chunks:
1. **`CHAR-001` Compatibility:** The base `ProjectivePlane` typeclass must not assert Fano's non-collinearity axiom or Desargues's closure. This ensures that $\mathbb{P}^2(\mathbb{F}_2)$ remains a sound model of `ProjectivePlane`.
2. **`DESCENT-001` Compatibility:** `idealLine : Line` in `Theory/Hierarchy.lean` directly reflects the line $H_\infty : [0:0:1]$ tested in `UnitTests.GeometryCases.affine_descent_parallelism_fano`.
3. **Build Gate:** `lake build Theory` must compile with 0 errors, 0 warnings, and zero `sorryAx`.
