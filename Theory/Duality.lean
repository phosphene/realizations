import Batteries
import Theory.Incidence

/-!
# Syntactic Projective Duality

This module formalizes the principle of projective duality in the synthetic setting.
In any projective plane, the primitive notions `Point` and `Line` can be interchanged
and the incidence relation transposed (`incident_dual l p := incident p l`).

## Epistemic Ground
Following G. T. Kneebone (1952), duality is a direct syntactic symmetry of the incidence
calculus: Axiom 1 (Unique Join) and Axiom 2 (Unique Meet) are formal duals of one another,
and the dual of a non-degenerate quadrangle is a non-degenerate quadrilateral (four lines,
no three concurrent).
-/

namespace Theory.Duality

open Theory.Incidence

/-- The dual incidence structure exchanges `Point` and `Line`.
A line `l` and point `p` are incident in the dual plane iff `p` is incident with `l`
in the primal plane. -/
@[instance_reducible]
def dualIncidenceStructure (Point Line : Type) [I : IncidenceStructure Point Line] :
    IncidenceStructure Line Point where
  incident l p := I.incident p l

/-- The dual plane signature:
If `(Point, Line)` forms a `ProjectivePlane`, then `(Line, Point)` satisfies the dual
projective incidence structure under transposed incidence.
The full formal proof of this transfer lives in the deductive closure (`Proofs/`). -/
class ProjectiveDuality (Point Line : Type) [pp : ProjectivePlane Point Line] where
  /-- The dual structure satisfies Axiom 1 (which corresponds to primal Axiom 2). -/
  dual_unique_join : ∀ (l₁ l₂ : Line), l₁ ≠ l₂ → ExistsUnique (fun p : Point => incident p l₁ ∧ incident p l₂)

  /-- Axiom 2 for the dual structure (which corresponds to primal Axiom 1). -/
  dual_unique_meet : ∀ (p₁ p₂ : Point), p₁ ≠ p₂ → ExistsUnique (fun l : Line => incident p₁ l ∧ incident p₂ l)

  /-- The dual structure possesses a complete quadrilateral (four lines, no three concurrent). -/
  dual_non_degenerate_frame :
    ∃ (l₁ l₂ l₃ l₄ : Line),
      l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₁ ≠ l₄ ∧
      l₂ ≠ l₃ ∧ l₂ ≠ l₄ ∧ l₃ ≠ l₄ ∧
      ¬ @concurrent Point Line pp.toIncidenceStructure l₁ l₂ l₃ ∧
      ¬ @concurrent Point Line pp.toIncidenceStructure l₁ l₂ l₄ ∧
      ¬ @concurrent Point Line pp.toIncidenceStructure l₁ l₃ l₄ ∧
      ¬ @concurrent Point Line pp.toIncidenceStructure l₂ l₃ l₄

/-- Canonical constructor for `ProjectiveDuality` directly from primal `ProjectivePlane` axioms.
By construction of `ProjectivePlane`, `dual_unique_join` is primal `unique_meet` and
`dual_unique_meet` is primal `unique_join`. -/
theorem ProjectiveDuality.ofPrimal (Point Line : Type) [pp : ProjectivePlane Point Line]
    (h_frame : ∃ (l₁ l₂ l₃ l₄ : Line),
      l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₁ ≠ l₄ ∧
      l₂ ≠ l₃ ∧ l₂ ≠ l₄ ∧ l₃ ≠ l₄ ∧
      ¬ @concurrent Point Line pp.toIncidenceStructure l₁ l₂ l₃ ∧
      ¬ @concurrent Point Line pp.toIncidenceStructure l₁ l₂ l₄ ∧
      ¬ @concurrent Point Line pp.toIncidenceStructure l₁ l₃ l₄ ∧
      ¬ @concurrent Point Line pp.toIncidenceStructure l₂ l₃ l₄) :
    ProjectiveDuality Point Line where
  dual_unique_join := pp.unique_meet
  dual_unique_meet := pp.unique_join
  dual_non_degenerate_frame := h_frame

end Theory.Duality
