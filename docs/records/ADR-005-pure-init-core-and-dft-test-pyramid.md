---
uri: realizations.docs.records/adr-005
title: "ADR-005: Pure-Init Core, Phosphene DFT Audits & 5-Tier Test Pyramid"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: accepted
date: 2026-12-19
tags:
  - adr
  - dft
  - test-pyramid
  - pure-init
  - module-graph
  - hygiene
  - cedar-vgd
---

# ADR-005: Pure-Init Core, Phosphene DFT Audits & 5-Tier Test Pyramid

## Context
Following the initial bootstrap (`ADR-001`–`ADR-004`) and a comprehensive architecture/specification review (PR #3), we identified four structural gaps relative to mature Phosphene DFT standards (`phosphene/exact`, `phosphene/quantale`, `phosphene/monoidal`):
1. **External Dependency Bleed:** `Theory/`, `Realizations/`, and `Proofs/` imported `Batteries` despite using zero Batteries declarations, inflating the core TCB.
2. **Unenforced Architectural Contracts:** Layer 1 disjointness (`Theory` $\perp$ `Realizations`), strict `Realizations` computability, and micro-module line budgets existed only in prose, while CI relied on an ad-hoc `grep` sorry check and a duplicated inline Python ledger check.
3. **Contract & Framing Drift:** `Verify/Challenge.lean` had an unclear scope boundary, `Verify/Main.lean` did not bind kernel-checked `Verify.Solution` proofs, and Cedar VGD was framed as a single evaluator-comparison seam despite `Theory/` being an axiomatic `Prop` specification.
4. **Missing Test Pyramid Base:** `UnitTests/` contained only 5 end-to-end geometric touchstones, lacking a fine-grained unit-test base, `Plausible` property/falsification suites, static linters, and a unified `lake test` driver—and the initial follow-up roadmap inverted DFT by placing proofs before building the pyramid base.

## Decision
1. **Pure-`Init` Core & `≤ 100`-Line Micro-Modules (Implemented in PR #3):**
   * Core libraries (`Theory/`, `Realizations/`, `Proofs/`) strictly depend on Lean 4 `Init` only; `Batteries` (and planned `Plausible`) are isolated to `UnitTests/` and `Verify/`.
   * Bundled `ComputableField` ops and decomposed `Realizations/FiniteFields` into `≤ 100`-line micro-modules (`Class.lean`, `F2.lean`, `F3.lean`).
   * Enforced mechanically in `lake exe RealizationsVerify` via `Verify/Hygiene.lean` (`≤ 100`-line cap, UTF-8), `Verify/ModuleGraph.lean` (`env.allImportedModuleNames`), `Verify/AxiomAudit.lean` (strict whitelist + hard `Realizations` computability + `Verify.Solution` audit), and `warningAsError = true`.
2. **Option B `Verify/Challenge.lean` & Two-Seam Cedar VGD (Implemented in PR #3):**
   * `Verify/Challenge.lean` imports `Theory/` and `Realizations/` (freezing both synthetic contracts and concrete realization soundness contracts while `Solution.lean` discharges them via `Proofs/`).
   * Reframed Cedar VGD in `docs/METHODOLOGY.md` into two explicit seams: Deductive Model-Soundness (`Proofs/`) and Executable Algorithmic-vs-Relational Cross-Checking (`UnitTests/`).
   * Unified local and CI ledger checks on `scripts/verify_ledger.py` with real Lean declaration symbol resolution.
3. **5-Tier DFT Test Pyramid & Test-First Roadmap (Codified in `docs/TESTING_DFT.md`):**
   * Codified a 5-tier verification pyramid: Tier 1 (Static/Lint/Snapshots) → Tier 2 (Fine-grained Unit & Exhaustive Oracles) → Tier 3 (`Plausible` Properties & Active Falsification) → Tier 4 (Ledger-Bound Touchstones) → Tier 5 (Kernel Proofs, Contracts & Multi-Kernel Replay).
   * Adopted a dual-executable (`RealizationsUnitTests`, `RealizationsVerify`) plus unified `@[test_driver]` (`lake test`) runner topology.
   * Reordered upcoming execution so **Milestone 1** builds the pyramid base (Tiers 1–3) *before* proving the canonical `ProjectivePlane` soundness bridge (Milestone 2), general synthetic duality/Playfair/Ledger promotion (Milestone 3), and configurations + multi-kernel replay (Milestone 4).

## Consequences
* Core mathematical modules remain zero-dependency, 100% computable in `Realizations/`, and bounded to `≤ 100` lines by kernel-checked CI gates.
* Every future mathematical addition (starting with `F5` and `Realizations/Canonical.lean`) is tested and falsified at Tiers 2–3 before deductive proof investment at Tier 5.
