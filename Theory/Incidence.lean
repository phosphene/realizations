/-!
# Minimal Synthetic Incidence Structure

This module establishes the purely synthetic, coordinate-free foundation for
projective plane geometry following G. T. Kneebone and J. G. Semple (*Algebraic Projective
Geometry*, Oxford, 1952) and Jeremy Avigad (*Mathematical Logic and Computation*, 2022).

## Architectural Invariants (Phosphene Lean 4 Standards)
1. **Zero Coordinates:** No field arithmetic, no vector coordinates, no finite field types.
2. **Open-World Assumption (OWA):** Neither Fano's non-collinearity axiom nor Desargues's
   closure axiom is assumed here. The model class `Mod(ProjectivePlane)` remains an
   approximative envelope containing both characteristic 2 geometries (such as `P²(F₂)`,
   touchstone `CHAR-001`) and Desarguesian/Pappian continuous geometries.
3. **Pure Logic-Only Stack:** Relies strictly on Lean 4 core (`Init`), zero external deps.
-/

namespace Theory.Incidence

universe u

/-- Explicit uniqueness predicate in the core logic-only stack (`Init + Batteries`). -/
def ExistsUnique {α : Type u} (p : α → Prop) : Prop :=
  ∃ x : α, p x ∧ ∀ y : α, p y → y = x

/-- An uninterpreted incidence structure consists of carrier types `Point` and `Line`
with a primitive binary incidence relation `incident`. -/
class IncidenceStructure (Point Line : Type) where
  incident : Point → Line → Prop

export IncidenceStructure (incident)

/-- Three points are collinear if there exists a line incident with all three. -/
def collinear {Point Line : Type} [IncidenceStructure Point Line] (p q r : Point) : Prop :=
  ∃ l : Line, incident p l ∧ incident q l ∧ incident r l

/-- Three lines are concurrent if there exists a point incident with all three. -/
def concurrent {Point Line : Type} [IncidenceStructure Point Line] (l₁ l₂ l₃ : Line) : Prop :=
  ∃ p : Point, incident p l₁ ∧ incident p l₂ ∧ incident p l₃

/-- A Projective Plane is an incidence structure satisfying the three foundational
axioms of projective incidence (Semple & Kneebone §1.1).

Notice that this definition leaves Fano's harmonic quadrangle configuration unconstrained,
admitting both Fano planes (where diagonal points are collinear) and non-Fano planes. -/
class ProjectivePlane (Point Line : Type) extends IncidenceStructure Point Line where
  /-- Axiom 1 (Unique Join): Any two distinct points are incident with exactly one line. -/
  unique_join : ∀ (p₁ p₂ : Point), p₁ ≠ p₂ → ExistsUnique (fun l : Line => incident p₁ l ∧ incident p₂ l)

  /-- Axiom 2 (Unique Meet): Any two distinct lines are incident with exactly one point. -/
  unique_meet : ∀ (l₁ l₂ : Line), l₁ ≠ l₂ → ExistsUnique (fun p : Point => incident p l₁ ∧ incident p l₂)

  /-- Axiom 3 (Non-Degenerate Frame): There exist four points such that no three are collinear.
      This rules out degenerate geometries (e.g., single lines or pencils of lines). -/
  non_degenerate_quadrangle :
    ∃ (p₁ p₂ p₃ p₄ : Point),
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧
      p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
      ¬ @collinear Point Line toIncidenceStructure p₁ p₂ p₃ ∧
      ¬ @collinear Point Line toIncidenceStructure p₁ p₂ p₄ ∧
      ¬ @collinear Point Line toIncidenceStructure p₁ p₃ p₄ ∧
      ¬ @collinear Point Line toIncidenceStructure p₂ p₃ p₄

end Theory.Incidence
