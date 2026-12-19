---
uri: realizations.docs.records/adr-001
title: "ADR-001: Bootstrap & Computable Algebraic Realizations"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: accepted
date: 2026-12-18
tags:
  - adr
  - bootstrap
  - finite-fields
  - projective-plane
  - affine-chart
---

# ADR-001: Bootstrap & Computable Algebraic Realizations

## Context
Projective geometry can be developed either synthetically (abstract axioms) or algebraically (via coordinates). Traditional interactive theorem proving (ITP) environments often suffer from two failure modes:
1. **Vacuous Formalization:** Abstract theories are developed without computable models, masking subtle contradictions or vacuous hypotheses.
2. **Dependent Quotient Blowup:** Defining projective coordinates via equivalence quotients over $K^3 \setminus \{0\}$ breaks computational decidability and clogs Lean's runtime evaluator with proof terms.

## Decision
1. **Zero-Mathlib Toolchain:** Pinned Lean 4.36.0 with Lake and Batteries v4.36.0.
2. **Computable Layer 1 Realizations:**
   * Constructed `F2` ($\mathbb{Z}/2\mathbb{Z}$) and `F3` ($\mathbb{Z}/3\mathbb{Z}$) as pure inductive types with explicit algebraic operations.
   * Defined unindexed homogeneous records `Point3` and `Line3` in `Realizations/ProjectivePlane.lean`.
   * Implemented meet and join as total algebraic cross-products in `Type`, eliminating Euclidean case-splits.
   * Evaluated incidence as decidable boolean reflection (`incidentBool`).
3. **Projective Hierarchy via Distinguished Elements:**
   * In `Realizations/AffineChart.lean`, derived the affine plane by distinguishing $H_\infty : [0 : 0 : 1]$ ($z = 0$).
   * Defined parallelism without case-splitting by testing whether the projective meet of two lines lies on $H_\infty$.

## Consequences
* Fast, native execution in compiled Lean 4 (~microseconds per configuration check).
* Zero Mathlib overhead in the TCB.
* Computational reflection enabled via `#guard F2.checkLaws = true` and `#guard F3.checkLaws = true`.
