---
uri: realizations.docs.records/adr-003
title: "ADR-003: Synthetic Theory Chunking & Open-World Invariants"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: accepted
date: 2026-12-19
tags:
  - adr
  - synthetic-theory
  - open-world-assumption
  - incidence
  - duality
  - hierarchy
---

# ADR-003: Synthetic Theory Chunking & Open-World Invariants

## Context
Stepping into `Theory/` presents two critical risks:
1. **Context Window Exhaustion:** Attempting to formalize synthetic incidence, duality, configurations (Desargues, Pappus, Fano), and the projective hierarchy all in one turn leads to shallow proofs or token budget overflows.
2. **Premature Axiom Hardening:** If the base `ProjectivePlane` typeclass accidentally includes Fano's non-collinearity axiom or Desargues's closure, the concrete finite realization $\mathbb{P}^2(\mathbb{F}_2)$ (where Fano fails, as documented in `CHAR-001`) would become an invalid model, breaking returnability.

## Decision
1. **Chunked Rollout Strategy:**
   * **Chunk 1:** `Theory/Incidence.lean` (minimal synthetic interface: abstract Point, Line, `incident : Point → Line → Prop`, and the 3 core axioms: unique join, unique meet, non-degenerate 4-point frame).
   * **Chunk 2:** `Theory/Duality.lean` (syntactic point-line swap and duality transfer signature).
   * **Chunk 3:** `Theory/Hierarchy.lean` (hierarchy layer tags and affine descent via distinguished line $H_\infty$).
2. **Open-World Compatibility:**
   * The base `ProjectivePlane` typeclass remains strictly minimal and open-world: it does not assume Fano or Desargues.
   * Special configuration properties are isolated as distinct additive typeclasses or predicates (`FanoPlane`, `DesarguesianPlane`), preserving $\mathbb{P}^2(\mathbb{F}_2)$ as a sound model of `ProjectivePlane`.
3. **In-Tree Hermetic Documentation:**
   * Codified the complete planning record in `docs/THEORY_PLAN.md` before generating code.

## Consequences
* Development remains modular, reviewable, and resilient within token budgets.
* Clean separation between minimal incidence planes and coordinatizable/Desarguesian planes.
* Fully backward-compatible with the executable realization `P²(F₂)` and test `UnitTests.GeometryCases.fano_diagonal_collinearity`.
