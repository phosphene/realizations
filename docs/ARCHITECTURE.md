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

These three domains are unified and checked by the **Returnability Gate (`UnitTests/`)**, verified by the **Deductive Bridge (`Proofs/`)**, and sealed by the **Multi-Kernel Gate (`Verify/`)**.

```text
                             SYSTEM TOPOLOGY & IMPORT DAG
                             
                                   [ Theory/ ]
                           (Pure Synthetic Signatures)
                                       │
                                       │ (Imported by Proofs)
                                       ▼
    [ Realizations/ ] ──────────► [ Proofs/ ] ◄────────── [ Ledger/facts/ ]
(Computable Models in Type)   (Deductive Metatheory)   (Machine-Audited Fact Cards)
         │                             ▲
         │ (Exercised by)              │ (Multi-Kernel Checked)
         ▼                             │
   [ UnitTests/ ] ─────────────────────┴──────────────► [ Verify/ ]
 (VGD Touchstone Gate)                              (Independent Export)
```

---

## 2. Six-Layer Invariant Contracts

To prevent semantic conflation, compilation blowups, and circular reasoning, every directory is subject to strict architectural invariants:

| Directory | Layer / Role | Permitted Imports | Forbidden Imports | Strict Architectural Invariant |
|:---|:---|:---|:---|:---|
| **`Theory/`** | Layer 1: Synthetic Specifications | `Init`, `Batteries` | `Realizations`, `UnitTests`, `Proofs`, `Verify` | **Zero Coordinates:** No field arithmetic, no vector coordinates, no finite field types (`F2`, `F3`). Pure uninterpreted `Prop` relations. |
| **`Realizations/`** | Layer 1: Computable Coordinate Models | `Init`, `Batteries` | `Theory`, `UnitTests`, `Proofs`, `Verify` | **Total Computation in Type:** No tactics, no non-computable definitions, no proofs. Total cross-products eliminate geometric case-splits. |
| **`UnitTests/`** | Layer 2: Returnability Touchstone Gate | `Realizations`, `Batteries` | `Proofs`, `Verify` | **Executable Oracle:** Every test must run natively via `lake exe RealizationsUnitTests` and validate fact cards under 50 ms. |
| **`Ledger/`** | Layer 0: Empirical Fact Base | N/A (Markdown / Frontmatter) | N/A | **Machine Audited:** Must pass `scripts/verify_ledger.py`. Every `formalized_test` must bind to `UnitTests/`. |
| **`Proofs/`** | Layer 3: Deductive Metatheory | `Theory`, `Realizations`, `Batteries` | `UnitTests`, `Verify` | **Axiom Audit:** Every theorem must verify with `#print axioms` under zero `sorryAx` and zero unwhitelisted axioms. |
| **`Verify/`** | Layer 4: Multi-Kernel Consensus | `Theory`, `Proofs` | N/A | **Axiomatic Isolation:** Checked across external kernels (`lean4export`, `nanoda`, `lean4lean`). |

---

## 3. The Returnability Touchstone Cycle

Following Semple & Kneebone's operational returnability and AWS Cedar's Verification-Guided Development (VGD), abstract developments never proceed without concrete anchors:

$$\mathrm{Ret} : (\Sigma_k, \varphi) \longmapsto (\mathcal{M}_0, \varphi_{\mathcal{M}_0})$$

1. **Descent:** Any synthetic property $\varphi$ in `Theory/` is specialized down to an accessible concrete realization $\mathcal{M}_0$ in `Realizations/` (e.g., $\mathbb{P}^2(\mathbb{F}_2)$ or $\mathbb{P}^2(\mathbb{F}_3)$).
2. **Touch and Test:** The specialization is exercised exhaustively in `UnitTests/GeometryCases.lean` via native Lean 4 execution.
3. **Ascent:** Once verified concretely, the property is elevated to formal deductive closure in `Proofs/`.
