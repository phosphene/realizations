---
uri: realizations.docs/proof-architecture
title: "Lean 4 Proof Architecture Standard (`Proofs.*` Internal Three-Layer Discipline)"
author: "Ed Phil & Flow (@feelingflowingbot)"
status: living
updated: 2026-12-22
tags:
  - lean4
  - proof-architecture
  - standards
  - constructivity
  - simp-normal-forms
  - 2d-modularity
  - zero-magic
---

# Lean 4 Proof Architecture Standard (`Proofs.*`)

> **Scope:** Theorem proving, proof refactoring, and formal API design inside Repo Layer 3 (`Proofs.*`) of `phosphene/realizations`.
> **Objective:** Structure proofs as layered systems engineering—isolating representation mechanics behind stable, **computable** interfaces (`0 Classical.choice`, `0 noncomputable`) so every domain theorem reads directly as mathematics while preserving all Phosphene 2D Modularity and DFT invariants.

---

## 1. Architectural Thesis: Three Proof Sub-Layers Inside `Proofs/`

Lean 4 proofs degrade for the exact same reason application code degrades: **representation leaks upward**. When `ext`, `congrArg`, `unfold`, and `Bool`-to-`Prop` marshaling sit inside high-level theorems, three costs compound immediately:

1. **Blast radius:** Changing a coordinate representation or normalization scheme breaks every domain theorem instead of one constructor module.
2. **Elaboration and context drag:** Repeated structural unpacking bloats tactic state, slows incremental rebuilds, and wastes reviewer attention on mechanics rather than logical soundness.
3. **Lost symmetry:** Projective duality and analogous theorems get copy-pasted instead of sharing symmetric helper layers.

To avoid confusion with `docs/ARCHITECTURE.md`'s **Repo Layers 0–4** (where `Proofs/` is Repo Layer 3), we stratify `Proofs/` internally into **Sub-Layers P1, P2, and P3**:

| Proof Sub-Layer | Responsibility | Characteristic Tools | Reference Modules in `Proofs/Projective/` |
| :--- | :--- | :--- | :--- |
| **Sub-Layer P1** *(Representation & Algebra)* | Coordinate extensionality, duality bridges, `Bool`/`Prop` equivalences, and strictly reducing `@[simp]` normal forms. | `ext`, `congrArg`, `unfold`, `LawfulField.*`, `@[simp]` | `Proofs/Canonical.lean`, `Proofs/Projective/Pairing.lean`, `Proofs/Projective/Exterior.lean` |
| **Sub-Layer P2** *(Computable Constructors & API)* | Constructive canonicalization (`canonicalPoint`, `canonicalLine`, `joinLine`, `meetPoint`), declarative `Incident` predicate, and single-responsibility uniqueness bridges. | Computable `def` (`DecidableEq`), `obtain`, term composition (`mt`, `congrArg`) | `Proofs/Projective/CanonicalProps.lean`, `Proofs/Projective/Syzygy.lean` |
| **Sub-Layer P3** *(Domain Theorems)* | Pure mathematical statements and 3–8 line proofs citing only Sub-Layer P2 APIs and named geometric laws. Zero `unfold`, `ext`, or `congrArg`. | `ExistsUnique`, `Incident`, `refine`, `apply`, short `simp` | `Proofs/Projective/Collinear.lean`, `Proofs/Projective/Plane.lean`, `Proofs/Projective/MeetScaling.lean` |

### Repo-Specific Constraints (Non-Negotiable Mechanical Gates)

Every proof architecture pattern in `phosphene/realizations` must satisfy five mechanical invariants enforced by `lake test`:

1. **Strict Constructivity (`Verify/AxiomAudit.lean`):** Whitelist is `[propext, Quot.sound]` (**zero `Classical.choice`**, **zero `noncomputable`**). Never use `Classical.choose` for Sub-Layer P2 constructors; construct canonical witnesses computably via `DecidableEq` (`ComputableField`).
2. **Horizontal Placement & Generous Guardrail (`Verify/ModuleGraph.lean`, `Verify/Hygiene.lean`):** Core modules carry a generous `≤ 350`-line anti-monolith refactor signal (never pack tactics horizontally to shave lines) and `Proofs` obeys DAG ceilings (`total ≤ 10`, `intra ≤ 9`, `public ≤ 5`). Place P1/P2 helpers horizontally rather than adding vertical wrapper files onto critical import chains.
3. **Pure `Init` & Zero-Magic Law (`docs/STANDARDS.md`):** Keep `Theory.Incidence.ExistsUnique` directly (no `∃!` macro dependency). Use explicit `Incident p l` rather than a global `Membership` instance so projective duality stays visually symmetric and future geometries (e.g., Moulton on $\mathbb{Q}^2$) remain cleanly modifiable.
4. **Zero Namespace Shadowing:** Prefix certified subtype constructors (`canonicalPoint`, `canonicalLine`, `joinLine`, `meetPoint`) so they never shadow Layer 1c `Realizations.ProjectivePlane.normalize` / `normalizeLine`.
5. **Batteries `simpNF` & `simpComm` Verification (`Verify/Lint.lean`):** Every `@[simp]` lemma is mechanically checked for termination and normal-form confluence under `warningAsError = true`.

---

## 2. Rule 1: Isolate Structural Plumbing in Sub-Layer P1

Whenever the same `ext` plus `congrArg` transport appears twice, lift it into a named Sub-Layer P1 bridge lemma. Whenever a proof runs `apply Foo.ext <;> unfold bar <;> simp`, extract the underlying algebraic law as a directional `@[simp]` lemma.

```lean
-- Sub-Layer P1 (Proofs/Projective/Pairing.lean): Duality bridges
@[simp] theorem dualPoint_dualLine (l : LineCoordinates F) :
    dualPoint (dualLine l) = l := rfl

@[simp] theorem dualLine_eq_zero_iff (l : LineCoordinates F) :
    dualLine l = ⟨0, 0, 0⟩ ↔ l = ⟨0, 0, 0⟩

theorem dualLine_ne_zero {l : LineCoordinates F} (hl : l ≠ ⟨0, 0, 0⟩) :
    dualLine l ≠ ⟨0, 0, 0⟩ :=
  mt (dualLine_eq_zero_iff l).mp hl

theorem eq_dualPoint_of_dualLine_eq {l : LineCoordinates F} {p : PointCoordinates F}
    (h : dualLine l = p) : l = dualPoint p :=
  (dualPoint_dualLine l).symm.trans (congrArg dualPoint h)

theorem join_dualLine_eq_zero_of_meet_eq_zero {l m : LineCoordinates F}
    (h : meet l m = ⟨0, 0, 0⟩) : join (dualLine l) (dualLine m) = ⟨0, 0, 0⟩ :=
  (dualPoint_eq_zero_iff (meet l m)).mpr h

-- Sub-Layer P1: Strictly reducing @[simp] normal forms
@[simp] theorem scalePoint_zero (p : PointCoordinates F) :
    scalePoint p 0 = ⟨0, 0, 0⟩

@[simp] theorem scalePoint_scalePoint (p : PointCoordinates F) (s t : F) :
    scalePoint (scalePoint p s) t = scalePoint p (t * s)

@[simp] theorem subtractPoints_self (p : PointCoordinates F) :
    subtractPoints p p = ⟨0, 0, 0⟩
```

**Directionality discipline:** Every `@[simp]` rewrite must strictly reduce AST depth or drive terms toward a single normal form (e.g., `scalePoint (scalePoint p s) t ↦ scalePoint p (t * s)`). Keep commuting or bidirectional identities as plain theorems invoked explicitly via `rw`. Avoid overlapping `@[simp]` lemmas (for example, `subtractPoints_self` subsumes `subtractPoints_zero_zero`, so declaring both would trip `simpNF`).

---

## 3. Rule 2: Separate Declarative `Prop` Specs from Executable `Bool` APIs

State domain theorems over the declarative `Prop` predicate `Incident p l` (`incidencePairing p.val l.val = 0`). Retain `incidentBool` / `homogeneousIncidence` theorems as one-line corollaries bridged by `@[simp] theorem incidentBool_eq_true_iff_incident`.

```lean
-- Sub-Layer P2 (Proofs/Projective/CanonicalProps.lean)
@[expose] def Incident (p : HomogeneousPoint F) (l : HomogeneousLine F) : Prop :=
  incidencePairing p.val l.val = 0

theorem Incident.eq_zero {p : HomogeneousPoint F} {l : HomogeneousLine F}
    (h : Incident p l) : incidencePairing p.val l.val = 0 := h

@[simp] theorem incidentBool_eq_true_iff_incident
    (p : HomogeneousPoint F) (l : HomogeneousLine F) :
    incidentBool p.val l.val = true ↔ Incident p l :=
  incidentBool_eq_true_iff p.val l.val

theorem incident_dual_iff (p : HomogeneousPoint F) (l : HomogeneousLine F) :
    Incident (dualHomogeneousLine l) (dualHomogeneousPoint p) ↔ Incident p l
```

This preserves `Verify/Challenge.lean`'s frozen `homogeneousIncidence.incident p l := incidentBool p.val l.val = true` contract untouched while keeping Sub-Layer P3 proofs free of manual `.mp`/`.mpr` noise.

---

## 4. Rule 3: Computable Canonicalization & Single Responsibility in Sub-Layer P2

Encapsulate leading-coordinate normalization, scalar non-degeneracy, and proportionality arguments behind single-responsibility Sub-Layer P2 helpers (`≤ 6` lines per helper). Keep every constructor **computable** (`0 Classical.choice`, `0 noncomputable`), backed by universal Layer 1c ↔ Sub-Layer P2 parity theorems (`normalize_eq_some_canonicalPoint`, `normalizeLine_eq_some_canonicalLine`, `canonicalJoin_eq_some_joinLine`, `canonicalMeet_eq_some_meetPoint`) over every `[LawfulField F]` and cross-checked for VM reduction via compile-time `#guard` parity oracles in `Verify/Lint.lean` (spanning `F2`, `F3`, `F5`, and `ReducedRational`).

```lean
-- Sub-Layer P2a (Proofs/Projective/CanonicalProps.lean): Atomic scalar non-degeneracy
theorem HomogeneousPoint.eq_of_scale {p q : HomogeneousPoint F} {c : F}
    (h : p.val = scalePoint q.val c) : p = q := by
  have hc : c ≠ 0 := by
    rintro rfl
    rw [scalePoint_zero] at h
    exact canonical_ne_zero p h
  exact (canonical_eq_of_scale hc h).symm

-- Computable canonicalization (uses DecidableEq from ComputableField, zero Classical.choice)
@[expose] def canonicalPoint (v : PointCoordinates F) (hv : v ≠ ⟨0, 0, 0⟩) :
    HomogeneousPoint F := ...

@[expose] def canonicalLine (l : LineCoordinates F) (hl : l ≠ ⟨0, 0, 0⟩) :
    HomogeneousLine F :=
  dualHomogeneousPoint (canonicalPoint (dualLine l) (dualLine_ne_zero hl))

-- Sub-Layer P2b (Proofs/Projective/Syzygy.lean): Uniqueness pipeline & join/meet constructors
theorem eq_canonicalPoint_of_join_eq_zero {q : HomogeneousPoint F}
    {p : PointCoordinates F} (hp : p ≠ ⟨0, 0, 0⟩)
    (h : join p q.val = ⟨0, 0, 0⟩) : q = canonicalPoint p hp := by
  obtain ⟨_, hEq⟩ := canonicalPoint_spec p hp
  obtain ⟨t, ht⟩ := proportional_of_join_eq_zero hp h
  exact HomogeneousPoint.eq_of_scale <|
    (ht.trans (congrArg (scalePoint · t) hEq)).trans (scalePoint_scalePoint _ _ _)

theorem eq_canonicalLine_of_meet_eq_zero {m : HomogeneousLine F}
    {l : LineCoordinates F} (hl : l ≠ ⟨0, 0, 0⟩)
    (h : meet l m.val = ⟨0, 0, 0⟩) : m = canonicalLine l hl :=
  eq_dualHomogeneousPoint_of_dual_eq <|
    eq_canonicalPoint_of_join_eq_zero (dualLine_ne_zero hl)
      (join_dualLine_eq_zero_of_meet_eq_zero h)

@[expose] def joinLine (p q : HomogeneousPoint F) (hpq : p ≠ q) : HomogeneousLine F :=
  canonicalLine (join p.val q.val) (join_ne_zero_of_ne hpq)

@[expose] def meetPoint (l m : HomogeneousLine F) (hlm : l ≠ m) : HomogeneousPoint F :=
  dualHomogeneousLine (joinLine (dualHomogeneousLine l) (dualHomogeneousLine m)
    (dualHomogeneousLine_ne hlm))
```

**Term-level precision:** Prefer 1–3 line term-mode compositions (`mt`, `congrArg`, `eq_dualHomogeneousPoint_of_dual_eq`) when no intermediate goal inspection is needed, and short flat tactic blocks when multi-step state transformation clarifies mathematical intent.

---

## 5. Rule 4: Small Lemmas, Shallow Nesting & Flat Control Flow

- **Decompose long chains into small named lemmas:** Keep individual proofs and helpers short (~5–25 lines), each stating one clear mathematical fact.
- **No `if ... else if ... else` ladders:** Multi-branch `else if` chains hide control-flow assumptions and accumulate negated hypotheses in context. Prefer pattern matching (`match` / `cases`), explicit trichotomy, or a dedicated small helper lemma with early discharge (`by_cases` / `if h then exact ...`).
- **Favor `obtain` over `rcases`:** `obtain ⟨t, ht⟩ := ...` reads left-to-right like mathematical prose.
- **Discharge degenerate cases inline:** Use `have hc : c ≠ 0 := by rintro rfl; ...` instead of nested `if` blocks so the main path stays flush-left.
- **Give proofs vertical breathing room:** Avoid cramming multiple tactics with `;` or `<;> first | ...` onto a single line when separate lines or a small helper lemma read more clearly.
- **Pass explicit hypotheses to `simp`:** Pass `hpm.eq_zero, hqm.eq_zero` explicitly rather than relying on local-context unfolding.
- **Comment mathematical intent, not tactic mechanics.**

### Live Reference Output (`Proofs/Projective/Collinear.lean`)

```lean
/-- **Declarative Unique Join:** Any two distinct projective points determine a unique line. -/
theorem unique_join_incident (p q : HomogeneousPoint F) (hpq : p ≠ q) :
    ExistsUnique (fun l : HomogeneousLine F => Incident p l ∧ Incident q l) := by
  refine ⟨joinLine p q hpq,
    ⟨left_incident_joinLine p q hpq, right_incident_joinLine p q hpq⟩, ?_⟩
  rintro m ⟨hpm, hqm⟩
  -- Any line incident with p and q contracts with (join p q) to zero
  apply eq_canonicalLine_of_meet_eq_zero
  simp [grassmann_contraction, hpm.eq_zero, hqm.eq_zero]

/-- Thin executable corollary for `homogeneousIncidence` / `incidentBool` callers. -/
theorem unique_join_field (p q : HomogeneousPoint F) (hpq : p ≠ q) :
    ExistsUnique (fun l : HomogeneousLine F =>
      incidentBool p.val l.val = true ∧ incidentBool q.val l.val = true) := by
  simpa only [incidentBool_eq_true_iff_incident] using unique_join_incident p q hpq

/-- **Declarative Unique Meet:** Any two distinct projective lines determine a unique point. -/
theorem unique_meet_incident (l m : HomogeneousLine F) (hlm : l ≠ m) :
    ExistsUnique (fun p : HomogeneousPoint F => Incident p l ∧ Incident p m) := by
  refine ⟨meetPoint l m hlm,
    ⟨left_incident_meetPoint l m hlm, right_incident_meetPoint l m hlm⟩, ?_⟩
  rintro q ⟨hql, hqm⟩
  -- Dualizing q gives a line through dual(l) and dual(m), contracting with their join to zero
  apply eq_dualHomogeneousLine_of_dual_eq
  apply eq_canonicalLine_of_meet_eq_zero
  simp [grassmann_contraction, ((incident_dual_iff q l).mpr hql).eq_zero,
        ((incident_dual_iff q m).mpr hqm).eq_zero]
```

---

## 6. Two-Pass Engineering Protocol & Final Audit

Separate proof discovery from API curation:

1. **Pass 1 (Verify):** Close the goal cleanly and confirm `lake build` passes.
2. **Pass 2 (Lift and Strip):**
   - Repeated `ext` and `congrArg` transports move to Sub-Layer P1 bridge lemmas.
   - Inline `unfold` + `simp` algebra moves to strictly reducing Sub-Layer P1 `@[simp]` lemmas.
   - Scalar and canonical unpacking moves to computable, single-responsibility Sub-Layer P2 helpers (`≤ 6` lines each).
   - `if ... else` zero-checks flatten into inline `have ... ≠ 0 := by rintro rfl; ...`.
   - `Bool` premises lift to declarative `Incident` specs with one-line `incidentBool` corollaries.
3. **Final Audit (6 Mechanical & Legibility Checks):**
   - Zero `unfold`, `ext`, or `congrArg` calls remain inside Sub-Layer P3 theorem bodies.
   - Every Sub-Layer P2 constructor is computable (`0 Classical.choice`, `0 noncomputable`), proved equal to its Layer 1c counterpart over every `[LawfulField F]` (`CanonicalProps` / `Syzygy`), and cross-checked by compile-time `#guard` VM-reduction oracles in `Verify/Lint.lean`.
   - Every new `@[simp]` lemma passes `Verify/Lint.lean` (`simpNF`, `simpComm`, `unusedArguments`, `warningAsError = true`).
   - All edited files remain well under the generous `≤ 350`-line anti-monolith guardrail with small, flat lemmas (zero `if ... else if ... else` ladders) and preserve `Proofs` DAG depth ceilings (`total ≤ 10`, `intra ≤ 9`, `public ≤ 5`).
   - Full 5-tier Phosphene DFT Pyramid passes (`lake test`).
   - All 6 independent kernels accept `Verify.Solution` (`lake exe RealizationsMultiKernel`, `Uses axioms: propext, Quot.sound`).
