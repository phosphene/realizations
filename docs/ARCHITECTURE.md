---
uri: realizations.docs/architecture
title: "System Architecture & Invariant Contracts"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: living
updated: 2026-12-21
tags:
  - architecture
  - topology
  - invariants
  - layers
  - spec
  - lean4
  - touchstones
---

# System Architecture & Invariant Contracts

> This document specifies the module topology, three-way Layer 1 separation (`Theory/` ⊥ `Spec/` ⊥ `Realizations/`), unidirectional import DAG, and verification invariants for `phosphene/realizations`.

---

## 1. System Topology & Three-Way Layer 1 Triad

Following AWS Cedar (`Cedar/Spec/` sovereignty) and Semple & Kneebone, `phosphene/realizations` separates its foundation into **three strictly disjoint pure-`Init` pillars** above the empirical `Ledger/`:

1. **Synthetic Theory (`Theory/` — Layer 1a):** Pure coordinate-free axiomatic `Prop` laws characterizing open-world model classes $\mathrm{Mod}(\Sigma)$.
2. **Sovereign Executable Reference Spec (`Spec/` — Layer 1b):** Top-level, coordinate-free, proof-free `Type` operational semantics (`FiniteIncidence`, `FiniteAffineDescent`, `join`/`meet`/`parallel`/`checkProjectivePlane`)—the exact AWS Cedar `Cedar/Spec/` counterpart.
3. **Concrete Coordinate Realizations (`Realizations/` — Layer 1c):** Descartes's fast algebraic implementations over finite fields $\mathbb{F}_q$ in pure `Type` (zero proofs/tactics).

```text
                      SYSTEM TOPOLOGY & IMPORT DAG
                    (arrows: `depends on / imports`)

Layer 4:  [ Verify/ ] ──────────────► Theory/, Spec/, Realizations/, Proofs/, Lean, Batteries
                                           ▲      ▲           ▲
Layer 3:  [ Proofs/ ] ─────────────────────┴──────┴───────────┤  (Cedar/Thm/: Spec → Theory & Subtypes)
                                                  │           │
Layer 2:  [ UnitTests/ ] ─────────────────────────┴───────────┤  (Cedar Differential Seam: Realizations == Spec)
                                                              │
Layer 1:  [ Theory/ ]   ∥   [ Spec/ ]   ∥   [ Realizations/ ]  (three-way disjoint; pure Init)

Layer 0:  [ Ledger/ ]   (CommonMark/YAML corpus; audited against UnitTests/ & Proofs/)
```

---

## 2. Five-Layer (Seven-Component) Invariant Contracts

| Directory | Layer / Role | Permitted Imports | Forbidden Imports | Strict Architectural Invariant |
|:---|:---|:---|:---|:---|
| **`Ledger/`** | Layer 0: Empirical Fact Base | N/A (CommonMark + YAML Frontmatter) | N/A | **Machine Audited:** Must pass `scripts/verify_ledger.py` with real Lean symbol resolution. |
| **`Theory/`** | Layer 1a: Axiomatic Specifications | `Init` only | `Spec`, `Realizations`, `UnitTests`, `Proofs`, `Verify`, `Batteries`, `Plausible`, `Aesop`, `Mathlib` | **Zero Coordinates:** Pure uninterpreted `Prop` relations and open-world axioms; `≤ 100` lines/file, DAG depth `≤ 1`, zero internal barrels. |
| **`Spec/`** | Layer 1b: Sovereign Executable Spec | `Init` only | `Theory`, `Realizations`, `UnitTests`, `Proofs`, `Verify`, `Batteries`, `Plausible`, `Aesop`, `Mathlib` | **AWS Cedar `Spec/` Purity:** Coordinate-free `Type` semantics; zero `Prop` proofs/tactics, `0 noncomputable`, `≤ 100` lines/file, DAG depth `≤ 1`, zero internal barrels. |
| **`Realizations/`** | Layer 1c: Computable Coordinate Models | `Init` only | `Theory`, `Spec`, `UnitTests`, `Proofs`, `Verify`, `Batteries`, `Plausible`, `Aesop`, `Mathlib` | **100% Computable in `Type`:** Zero `Prop` fields/proofs/tactics, `0 noncomputable`, `≤ 100` lines/file, DAG depth `≤ 3`, zero internal barrels. |
| **`UnitTests/`** | Layer 2: Touchstones & Differential Oracles | `Spec`, `Realizations`, `Init`, `Batteries`, `Plausible` | `Proofs`, `Verify` | **Differential & Pyramid Oracle:** Cross-tests `Realizations == Spec` via `Plausible`, runs Tier 2 units, Tier 3b falsification, and Tier 4 Ledger touchstones. |
| **`Proofs/`** | Layer 3: Deductive Bridge (`Cedar/Thm/`) | `Theory`, `Spec`, `Realizations`, `Init` only | `UnitTests`, `Verify`, `Batteries`, `Plausible`, `Aesop`, `Mathlib` | **All Subtypes & Proofs Live Here:** Owns `LawfulField`, `HomogeneousPoint`/`HomogeneousLine`, `Spec → Theory` soundness, parametric `ProjectivePlane`/Fano/Desargues/Pappus, and `CounterModels`; strictly constructive whitelist `[propext, Quot.sound]` (`0 Classical.choice`), `≤ 100` lines/file, DAG depth `≤ 10` total / `≤ 9` intra, zero internal barrels. |
| **`Verify/`** | Layer 4: Contract & Verification Gate | `Theory`, `Spec`, `Realizations`, `Proofs`, `Init`, `Lean`, `Batteries` | `UnitTests` | **Frozen Contract Boundary & 6-Kernel Apex:** `Challenge.lean` imports `Theory`, `Spec`, `Realizations` only (zero `Proofs`); `Solution.lean` privately imports `Proofs.*`, audited by `Comparator.lean`, `AxiomAudit.lean`, `LedgerAudit.lean`, and native `Verify/MultiKernel.lean` (`lake exe RealizationsMultiKernel`, 6 independent kernels). |

> **Mechanical Enforcement:** Three-way Layer 1 disjointness (`Theory` $\perp$ `Spec` $\perp$ `Realizations`), pure-`Init` core purity, hard `0 noncomputable` on both `Spec/` and `Realizations/`, static Batteries linters (including `unusedArguments`), and the **2D Modularity Invariant** (`≤ 100` lines/file × per-library import DAG depth ceilings × zero internal barrel imports) are all mechanically enforced in CI by `lake test` (`Verify/Hygiene.lean`, `Verify/ModuleGraph.lean`, `Verify/Lint.lean`, `Verify/AxiomAudit.lean`).

---

## 3. The Returnability Touchstone Cycle

$$\mathrm{Ret} : (\Sigma_k, \varphi) \longmapsto (\mathcal{M}_0, \varphi_{\mathcal{M}_0})$$

1. **Descent:** Any synthetic property $\varphi$ in `Theory/` is realized via `Spec/` and concrete coordinate models in `Realizations/` ($\mathbb{P}^2(\mathbb{F}_2)$, $\mathbb{P}^2(\mathbb{F}_3)$, $\mathbb{P}^2(\mathbb{F}_5)$).
2. **Touch and Differential Test:** `UnitTests/` runs unit oracles, `Plausible` differential cross-checks (`Realizations == Spec`), active falsification, and Ledger touchstones.
3. **Ascent:** Once grounded and validated, `Proofs/` lifts `Spec → Theory` via constructive reflection and seals contracts in `Verify/`.
