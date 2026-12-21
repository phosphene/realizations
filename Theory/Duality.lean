module

public import Theory.Incidence

@[expose] public section

/-!
# Syntactic Projective Duality

Formalizes the syntactic duality involution `I.dual` on bundled `IncidenceStructure` values.
Because `dual` exchanges `Point` and `Line` and transposes `incident`, double duality holds
definitionally (`I.dual.dual = I`) and dualizing a projective plane reduces to exhibiting a
complete quadrilateral (four lines, no three concurrent).
-/

namespace Theory.Duality

open Theory.Incidence

/-- Double syntactic duality is definitional. -/
theorem dual_dual (I : IncidenceStructure) : I.dual.dual = I := rfl

/-- Incidence in the dual structure is transposed primal incidence. -/
theorem dual_incident (I : IncidenceStructure) (l : I.Line) (p : I.Point) :
    I.dual.incident l p ↔ I.incident p l := Iff.rfl

/-- Collinearity in `I.dual` is concurrency in `I`. -/
theorem dual_collinear_iff_concurrent (I : IncidenceStructure) (l₁ l₂ l₃ : I.Line) :
    I.dual.collinear l₁ l₂ l₃ ↔ I.concurrent l₁ l₂ l₃ := Iff.rfl

/-- Concurrency in `I.dual` is collinearity in `I`. -/
theorem dual_concurrent_iff_collinear (I : IncidenceStructure) (p₁ p₂ p₃ : I.Point) :
    I.dual.concurrent p₁ p₂ p₃ ↔ I.collinear p₁ p₂ p₃ := Iff.rfl

/-- Constructor transferring `IsProjectivePlane I` to `IsProjectivePlane I.dual` once a
    non-concurrent complete quadrilateral is exhibited (`Proofs.Duality`). -/
theorem isProjectivePlane_dual_of_quadrilateral {I : IncidenceStructure}
    (hI : IsProjectivePlane I)
    (hQuad : ∃ l₁ l₂ l₃ l₄ : I.Line,
      l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₁ ≠ l₄ ∧
      l₂ ≠ l₃ ∧ l₂ ≠ l₄ ∧ l₃ ≠ l₄ ∧
      ¬ I.concurrent l₁ l₂ l₃ ∧ ¬ I.concurrent l₁ l₂ l₄ ∧
      ¬ I.concurrent l₁ l₃ l₄ ∧ ¬ I.concurrent l₂ l₃ l₄) :
    IsProjectivePlane I.dual where
  unique_join := hI.unique_meet
  unique_meet := hI.unique_join
  non_degenerate_quadrangle := hQuad

end Theory.Duality
