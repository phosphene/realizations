module

@[expose] public section

/-!
# Minimal Synthetic Incidence Structure

Purely synthetic, coordinate-free foundation for projective plane geometry following
J. G. Semple & G. T. Kneebone (*Algebraic Projective Geometry*, Oxford, 1952) and
Jeremy Avigad (*Mathematical Logic and Computation*, 2022).

## Architectural Invariants
1. **Zero Coordinates:** No field arithmetic, no vector coordinates, no finite field types.
2. **Plain-Data Bundled Structure:** `IncidenceStructure` carries only `(Point, Line, incident)`
   as an explicit first-class value (zero global typeclass registration), while
   `IsProjectivePlane I : Prop` states the three foundational axioms extrinsically.
3. **Open-World Assumption (OWA):** Fano, Desargues, and Pappus remain additive predicates.
-/

namespace Theory.Incidence

universe u

/-- Explicit uniqueness predicate in pure Lean 4 `Init`. -/
def ExistsUnique {α : Type u} (p : α → Prop) : Prop :=
  ∃ x : α, p x ∧ ∀ y : α, p y → y = x

/-- An uninterpreted incidence structure: carrier types `Point` and `Line` with a primitive
    binary incidence relation `incident`, bundled as a first-class plain-data value. -/
structure IncidenceStructure where
  Point : Type
  Line : Type
  incident : Point → Line → Prop

namespace IncidenceStructure

/-- Syntactic duality exchanges `Point` and `Line` and transposes incidence.
    Double duality is definitional (`I.dual.dual = I` by `rfl`). -/
def dual (I : IncidenceStructure) : IncidenceStructure where
  Point := I.Line
  Line := I.Point
  incident l p := I.incident p l

/-- Three points are collinear iff there exists a line incident with all three. -/
def collinear (I : IncidenceStructure) (p q r : I.Point) : Prop :=
  ∃ l : I.Line, I.incident p l ∧ I.incident q l ∧ I.incident r l

/-- Three lines are concurrent iff they are collinear in the dual incidence structure. -/
def concurrent (I : IncidenceStructure) (l₁ l₂ l₃ : I.Line) : Prop :=
  I.dual.collinear l₁ l₂ l₃

end IncidenceStructure

/-- Extrinsic `Prop` certificate that an `IncidenceStructure` satisfies the three
    foundational axioms of projective incidence (Semple & Kneebone §1.1), leaving
    Fano's, Desargues's, and Pappus's axioms unconstrained (open-world). -/
structure IsProjectivePlane (I : IncidenceStructure) : Prop where
  /-- Axiom 1 (Unique Join): Any two distinct points determine a unique line. -/
  unique_join : ∀ p₁ p₂ : I.Point, p₁ ≠ p₂ →
    ExistsUnique (fun l : I.Line => I.incident p₁ l ∧ I.incident p₂ l)
  /-- Axiom 2 (Unique Meet): Any two distinct lines determine a unique point. -/
  unique_meet : ∀ l₁ l₂ : I.Line, l₁ ≠ l₂ →
    ExistsUnique (fun p : I.Point => I.incident p l₁ ∧ I.incident p l₂)
  /-- Axiom 3 (Non-Degenerate Frame): Four points exist with no three collinear. -/
  non_degenerate_quadrangle :
    ∃ p₁ p₂ p₃ p₄ : I.Point,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧
      p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
      ¬ I.collinear p₁ p₂ p₃ ∧
      ¬ I.collinear p₁ p₂ p₄ ∧
      ¬ I.collinear p₁ p₃ p₄ ∧
      ¬ I.collinear p₂ p₃ p₄

end Theory.Incidence
