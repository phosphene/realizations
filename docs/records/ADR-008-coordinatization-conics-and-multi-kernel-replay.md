---
uri: realizations.docs/adr-008
title: "ADR-008: Coordinatization Configurations, Ideal-Element Conics & 6-Kernel Replay Apex"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: accepted
updated: 2026-12-19
tags:
  - adr
  - desargues
  - pappus
  - conic
  - circular-points
  - multi-kernel
  - leanexport
  - comparator
---

# ADR-008: Coordinatization Configurations, Ideal-Element Conics & 6-Kernel Replay Apex

## Context

With Milestone 3 ([ADR-007](ADR-007-synthetic-theorems-fano-independence-and-ledger-promotion.md)) complete, `phosphene/realizations` established purely synthetic duality & Playfair's axiom, two-sided syntactic independence of Fano's axiom across $\mathbb{P}^2(\mathbb{F}_2)$ and $\mathbb{P}^2(\mathbb{F}_3)$, and three promoted Ledger cards covering `characteristic` and `hierarchy_descent`.

To complete the **4-milestone Phosphene DFT Pyramid** ([`docs/TESTING_DFT.md`](../TESTING_DFT.md)) and achieve full 4-category coverage of the Geometric Fact Ledger (`characteristic`, `hierarchy_descent`, `coordinatization`, `ideal_element`), Milestone 4 must deliver:
1. Open-world **Desargues** and **Pappus** configuration predicates in `Theory/` alongside executable oracles in `Spec/` and zero-discard `Plausible` generators in `UnitTests/`.
2. Concrete **coordinatization (`COORD-001`)** and **ideal-element conic (`IDEAL-001`)** realizations and kernel-checked theorems, grounded in Semple & Kneebone's algebraic treatment of circular points at infinity and line-conic trichotomy without limits.
3. The **Tier 5+ Multi-Kernel Replay Apex**: an in-tree `Verify/Comparator.lean` contract signature/safety comparator plus real CI execution of independent external proof checkers bundled with Lean `v4.36.0` (`leanexport` + `lake check --paranoid`).

---

## Decision

### 1. Open-World Desargues & Pappus Configurations (`Theory/`, `Spec/`, `Proofs/`)
- Added [`Theory/Desargues.lean`](../../Theory/Desargues.lean) (`IsTriangle`, `IsPerspectiveFromPoint`, `IsPerspectiveFromLine`, `DesarguesAxiom`, `DualDesarguesAxiom`) and [`Theory/Pappus.lean`](../../Theory/Pappus.lean) (`IsPappusConfig`, `IsPappusCrossTriple`, `PappusAxiom`) — strictly open-world predicates, never baked into `ProjectivePlane`.
- Proved [`Proofs/DesarguesDual.lean`](../../Proofs/DesarguesDual.lean): purely synthetic duality involution (`dualDesargues_involutive`) over any abstract `ProjectivePlane`.
- Added [`Spec/Configurations.lean`](../../Spec/Configurations.lean) (`checkTriangle`, `checkDesargues`, `checkPappus`, `conicIntersections`, `ConicLineKind`, `classifyConicLine`, and single-pass `conicLineCounts`).
- Proved [`Proofs/Coordinatization.lean`](../../Proofs/Coordinatization.lean) (`pappus_f3_witness`), certifying a complete Pappus hexagon over $\mathbb{P}^2(\mathbb{F}_3)$ and promoting [`COORD-001`](../../Ledger/facts/COORD-001-pappus-hexagon-f3.md) to `status: proved`.

### 2. Ideal-Element Conics & Finite-Field Circular Points (`Realizations/Conic.lean`, `Proofs/IdealConic.lean`)
- Added [`Realizations/Conic.lean`](../../Realizations/Conic.lean) implementing the projective unit conic $x^2 + y^2 - z^2 = 0$, polar tangent lines `tangentLineAt`, and ideal conic intersections `idealConicPoints`.
- Over $\mathbb{F}_5$, $-1 = 4 = 2^2 = 3^2$, giving exact finite-field **circular points at infinity** $I = [1:2:0]$ and $J = [1:3:0]$ on $H_\infty : z = 0$ without complex extensions or limits.
- Proved [`Proofs/IdealConic.lean`](../../Proofs/IdealConic.lean) (`conic_ideal_trichotomy_f5`), certifying $I \neq J$, both lying on the unit conic and $H_\infty$, explicit secant ($H_\infty$), tangent (`[1:0:4]`), and exterior (`[0:1:2]`) lines, and the exact $6 + 15 + 10 = 31$ tangent/secant/exterior line partition of $\mathbb{P}^2(\mathbb{F}_5)$, promoting [`IDEAL-001`](../../Ledger/facts/IDEAL-001-conic-circular-points-f5.md) to `status: proved`.

### 3. Kernel-Hygiene Optimizations Uncovered by Multi-Kernel Replay
Running independent kernels exposed two concrete kernel-reduction and closure-purity findings that improved the entire pure-`Init` core:
1. **Enum `F5` & Bruhat Cell `allPoints`:** Encoding `F5` as a pure 5-constructor inductive enum (`Realizations/FiniteFields/F5.lean`, zero `Nat.mod`/`Fin` proof terms) and constructing `allPoints` via the duplicate-free Bruhat/Schubert cell decomposition `[0:0:1] ⊔ [0:1:z] ⊔ [1:y:z]` (`Realizations/ProjectivePlane.lean`, $O(q^2)$ with zero `eraseDups`) eliminated massive kernel WHNF overhead during uncompiled replay.
2. **Decoupling `Repr` & `_autoParam` from `ComputableField`:** `ComputableField` previously extended `Repr F` and defaulted `decEq := by infer_instance`. That pulled `Std.Format`, `Char.ofNat`, and `Lean.Syntax` into exported proof closures, causing `lean4lean` to reject `Std.Format.paren` (`unknown constant 'Char.ofNat'`). Removing `Repr F` and `_autoParam` from `ComputableField` (while keeping standalone `deriving Repr` on `F2`, `F3`, `F5`) purified the exported proof graph so **all 6 independent kernels accept it cleanly**.

### 4. Contract Comparator & 6-Kernel Independent Replay Apex (`Verify/Comparator.lean`, `scripts/verify_multikernel.sh`)
- Added [`Verify/Comparator.lean`](../../Verify/Comparator.lean) inspecting the compiled `Environment` of `Verify.Solution` against `Verify.Challenge`: every one of the 9 frozen `Prop` contracts must be a kernel theorem (`thmInfo`, zero universe parameters) whose type is structurally equal to the corresponding frozen `Verify.Challenge.*` constant.
- Added `scripts/verify_multikernel.sh` (superseded by native Lean `Verify/MultiKernel.lean` in [ADR-010](ADR-010-bundled-incidence-structure-and-lean-module-system.md)) and wired it as **Gate 3** of [`.github/workflows/ci.yml`](../../.github/workflows/ci.yml):
  1. Exports the exact transitive dependency closure of all 11 frozen contracts in `Verify.Solution` via `lake env leanexport` (~2,200 declarations, ~9.4 MB NDJSON).
  2. Replays that NDJSON export through **all 6 kernels bundled with Lean `v4.36.0`** via `lake check --from-export=... --paranoid` (inside `bubblewrap` sandbox on Linux CI; `--no-sandbox` flag for local macOS):
     - **Lean default kernel** (`leanchecker`, C++)
     - **Lean paranoid kernel** (`leanchecker-paranoid`, C++)
     - **`lean4lean`** (independent Lean-in-Lean kernel)
     - **`nanoda`** (independent Rust kernel)
     - **`con-leche`** (independent verified kernel, `--verified`)
     - **`con-ron`** (independent verified kernel, `--verified`)
  3. Replays `.olean`s directly via `lake env leanchecker -v Verify.Solution`.
- Set `defaultTargets = ["Theory", "Spec", "Realizations", "Proofs"]` in `lakefile.toml` so default Lake builds and `lake check` target strictly the pure-`Init` core.

---

## Consequences

- **Complete 4-Category Ledger Proof Coverage:** All 5 Ledger cards (`CHAR-001`, `CHAR-002`, `DESCENT-001`, `COORD-001`, `IDEAL-001`) span all 4 schema categories at `status: proved`, bound to both executable touchstones and kernel-checked theorems.
- **Zero Single-Kernel Trust in ~20 Seconds:** Every PR clears 6 independent kernel implementations across 3+ distinct codebases (C++, Rust, Lean) in ~20 seconds in CI, confirming exact axiom footprint `[propext, Quot.sound, Classical.choice]` with zero `sorryAx`, zero `Lean.ofReduceBool`, and zero `Lean.trustCompiler`.
- **100% Pure-`Init` Micro-Module Discipline Preserved:** All 36 core modules (`6 Theory`, `4 Spec`, `9 Realizations`, `17 Proofs`) remain strictly `≤ 100` lines, reachable from their root barrels, pure `Init`, and `0 noncomputable`.
