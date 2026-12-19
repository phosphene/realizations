---
uri: realizations.docs/architecture
title: "System Architecture & Invariant Contracts"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: living
updated: 2026-12-19
tags:
  - architecture
  - topology
  - invariants
  - layers
  - lean4
  - touchstones
---

# System Architecture & Invariant Contracts

> This document specifies the module topology, separation of concerns, import dependency DAG, and computational touchstone invariants for `phosphene/realizations`.

---

## 1. Tri-Partite System Topology

`phosphene/realizations` mediates between three distinct mathematical and computational domains:
1. **Synthetic Theory (`Theory/`):** Pure coordinate-free incidence structures in the tradition of von Staudt, Steiner, and Reye.
2. **Concrete Realizations (`Realizations/`):** Descartes's structure-reflecting label systems implemented as total computable linear algebra in `Type`.
3. **Empirical Ground (`Ledger/`):** A machine-audited fact base capturing Kneebone's First Revolution (the collection of concrete geometric facts) before deductive closure.

These domains are exercised by the **Returnability Touchstone Gate (`UnitTests/`)**, connected deductively by the **Deductive Bridge (`Proofs/`)**, and audited by the **Verification Gate (`Verify/`)**.

```text
                      SYSTEM TOPOLOGY & IMPORT DAG
                    (arrows: `depends on / imports`)

Layer 4:  [ Verify/ ] ──────────────► Theory/, Realizations/, Proofs/, Lean (Meta)
                                           ▲           ▲
Layer 3:  [ Proofs/ ] ─────────────────────┴───────────┤
                                                       │
Layer 2:  [ UnitTests/ ] ──────────────────────────────┤
                                                       │
Layer 1:  [ Theory/ ]   ∥   [ Realizations/ ]  (strictly disjoint; pure Init)

Layer 0:  [ Ledger/ ]   (CommonMark/YAML corpus; audited against UnitTests/ & Proofs/)
```

---

## 2. Five-Layer (Six-Component) Invariant Contracts

To prevent semantic conflation, dependency bloat, and circular reasoning, every directory is subject to strict architectural invariants:

| Directory | Layer / Role | Permitted Imports | Forbidden Imports | Strict Architectural Invariant |
|:---|:---|:---|:---|:---|
| **`Ledger/`** | Layer 0: Empirical Fact Base | N/A (CommonMark + YAML Frontmatter) | N/A | **Machine Audited:** Must conform to [`Ledger/SCHEMA.md`](../Ledger/SCHEMA.md). Every `formalized_test` binds to `UnitTests/`; every `proved` binds to `Proofs/`. |
| **`Theory/`** | Layer 1a: Synthetic Specifications | `Init` only (zero external deps) | `Realizations`, `UnitTests`, `Proofs`, `Verify`, `Batteries`, `Plausible`, `Mathlib` | **Zero Coordinates:** No field arithmetic, no vector coordinates, no finite field types (`F2`, `F3`). Pure uninterpreted `Prop` relations and open-world axioms. |
| **`Realizations/`** | Layer 1b: Computable Coordinate Models | `Init` only (zero external deps) | `Theory`, `UnitTests`, `Proofs`, `Verify`, `Batteries`, `Plausible`, `Mathlib` | **100% Computable in `Type`:** Zero `noncomputable` declarations, zero tactics/proofs, zero classical escapes. Total cross-products eliminate geometric case-splits. |
| **`UnitTests/`** | Layer 2: Returnability Touchstone Gate | `Realizations`, `Init`, `Batteries` (+ planned `Plausible`) | `Proofs`, `Verify` | **Executable Oracle:** Exercises concrete witnesses natively via `lake exe RealizationsUnitTests` and cross-checks algebraic operations against relational incidence semantics. |
| **`Proofs/`** | Layer 3: Deductive Bridge & Metatheory | `Theory`, `Realizations`, `Init` only | `UnitTests`, `Verify`, `Batteries`, `Plausible`, `Mathlib` | **Axiom & Soundness Discipline:** Proves concrete realizations satisfy synthetic axioms and proves synthetic theorems under whitelist `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`. |
| **`Verify/`** | Layer 4: Contract & Verification Gate | `Theory`, `Realizations`, `Proofs`, `Init`, `Lean`, `Batteries` | `UnitTests` | **Frozen Contract Boundary (Option B):** `Challenge.lean` freezes both synthetic contracts (`Theory/`) and realization soundness contracts (`Theory/` + `Realizations/`); `Solution.lean` discharges them via `Proofs/`. Audited in-tree by `AxiomAudit.lean` (and planned multi-kernel replay). |

> **Mechanical Enforcement:** Core dependency purity (zero `Batteries`/`Plausible`/`Aesop`/`Mathlib` in `Theory/`, `Realizations/`, `Proofs/`), Layer 1 disjointness (`Theory` $\perp$ `Realizations`), strict `Realizations` computability, and the `≤ 100`-line micro-module cap are mechanically enforced in CI by `lake exe RealizationsVerify` (`Verify/Hygiene.lean`, `Verify/ModuleGraph.lean`, `Verify/AxiomAudit.lean`).

---

## 3. The Returnability Touchstone Cycle

Following Semple & Kneebone's operational returnability and AWS Cedar's Verification-Guided Development (VGD), abstract developments never proceed without concrete anchors:

$$\mathrm{Ret} : (\Sigma_k, \varphi) \longmapsto (\mathcal{M}_0, \varphi_{\mathcal{M}_0})$$

1. **Descent:** Any synthetic property $\varphi$ in `Theory/` is specialized down to an accessible concrete realization $\mathcal{M}_0$ in `Realizations/` (e.g., $\mathbb{P}^2(\mathbb{F}_2)$ or $\mathbb{P}^2(\mathbb{F}_3)$).
2. **Touch and Test:** The specialization is exercised in `UnitTests/GeometryCases.lean` via native Lean 4 execution, cross-checking fast algebraic coordinate algorithms against exhaustive incidence semantics.
3. **Ascent:** Once validated concretely, the property is elevated to formal deductive closure in `Proofs/` and sealed by `Verify/`.
