---
uri: realizations.docs.records/adr-002
title: "ADR-002: Geometric Fact Ledger & VGD Touchstone Promotion"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: accepted
date: 2026-12-19
tags:
  - adr
  - ledger
  - touchstones
  - verification-guided-development
  - fano-plane
  - affine-descent
---

# ADR-002: Geometric Fact Ledger & VGD Touchstone Promotion

## Context
Following Semple & Kneebone's First Revolution, empirical and concrete geometric facts provide the necessary soil for rational deduction. In AWS Cedar's Verification-Guided Development (VGD), executable test suites (`CedarUnitTests`) function as an active touchstone gate before theorems are formalized.

We required a low-friction, machine-auditable mechanism to log concrete geometric facts, minimize coordinate witnesses, and bind them mechanically to executable Lean 4 unit tests.

## Decision
1. **Fact Ledger Schema (`Ledger/SCHEMA.md`):**
   * Decoupled Outward Metadata Envelope (YAML frontmatter validated via `phosphene.core.models.InvariantStatic` with `extra="forbid"`) from Inward Semantic Reality (CommonMark AST with Hot Lookup Tables and semantic coordinates).
   * Enforced four core categories: `characteristic`, `hierarchy_descent`, `ideal_element`, `coordinatization`.
   * Formalized four-stage promotion lifecycle: `collected` $\to$ `minimized` $\to$ `formalized_test` $\to$ `proved`.
2. **Automated Invariant Validator (`scripts/verify_ledger.py`):**
   * Verifies frontmatters via `FrontmatterManager(GeometricFactCard)` and parses bodies via `MarkdownEngine`.
   * Mechanically asserts that `status: formalized_test` requires a valid, non-empty `bindings.unit_test`.
3. **Touchstone Promotion:**
   * Seeded `CHAR-001` (Characteristic 2 complete quadrangle diagonal collinearity in $\mathbb{P}^2(\mathbb{F}_2)$).
   * Seeded `DESCENT-001` (Affine plane descent and line partition via $H_\infty : z = 0$ in $\mathbb{P}^2(\mathbb{F}_2)$).
   * Split `UnitTests/Main.lean` into `UnitTests/GeometryCases.lean` and promoted both cards to `formalized_test`.

## Consequences
* Fact cards cannot drift out of sync with code; CI mechanically halts if a `formalized_test` card lacks an active Lean test.
* `lake exe RealizationsUnitTests` confirms all concrete geometric witnesses at runtime.
