module

public import Theory.Incidence
public import Proofs.Algebra.LawfulField
public import Proofs.Canonical
import Proofs.Algebra.FieldLemmas
import Proofs.Projective.Exterior
import Proofs.Projective.Collinear

public section

/-!
# Proofs.Projective.Plane (Layer 3 — Parametric Constructive `IsProjectivePlane`)

Proves ONCE constructively (`0 Classical.choice`) for EVERY `[LawfulField F]` that
`homogeneousIncidence F` forms a `Theory.Incidence.IsProjectivePlane`. All Grassmann
machinery (`Pairing`, `Exterior`, `Collinear`) stays behind private `import`s.
-/

namespace Proofs.Projective

open Realizations
open Realizations.ProjectivePlane
open Theory.Incidence
open Proofs.Algebra
open Proofs.Algebra.LawfulField
open Proofs.Canonical

variable {F : Type} [ComputableField F] [LawfulField F]

/-- **Parametric Certified `IsProjectivePlane`** over any constructive `[LawfulField F]`. -/
theorem homogeneousIncidence_isProjectivePlane :
    IsProjectivePlane (homogeneousIncidence F) where
  unique_join := unique_join_field
  unique_meet := unique_meet_field
  non_degenerate_quadrangle := by
    let p1 : HomogeneousPoint F := ⟨⟨1, 0, 0⟩, by simp [isCanonicalPoint]⟩
    let p2 : HomogeneousPoint F := ⟨⟨0, 1, 0⟩, by simp [isCanonicalPoint]⟩
    let p3 : HomogeneousPoint F := ⟨⟨0, 0, 1⟩, by simp [isCanonicalPoint]⟩
    let p4 : HomogeneousPoint F := ⟨⟨1, 1, 1⟩, by simp [isCanonicalPoint]⟩
    have h10 : (1 : F) ≠ 0 := LawfulField.one_ne_zero
    refine ⟨p1, p2, p3, p4,
      HomogeneousPoint.ne_of_x_ne h10, HomogeneousPoint.ne_of_x_ne h10,
      HomogeneousPoint.ne_of_y_ne h10.symm, HomogeneousPoint.ne_of_y_ne h10,
      HomogeneousPoint.ne_of_x_ne h10.symm, HomogeneousPoint.ne_of_x_ne h10.symm,
      not_collinear_of_exteriorBracket_ne_zero (by rw [exteriorBracket_e1_e2_e3]; exact h10),
      not_collinear_of_exteriorBracket_ne_zero (by rw [exteriorBracket_e1_e2_u]; exact h10),
      not_collinear_of_exteriorBracket_ne_zero (by rw [exteriorBracket_e1_e3_u]; exact neg_ne_zero h10),
      not_collinear_of_exteriorBracket_ne_zero (by rw [exteriorBracket_e2_e3_u]; exact h10)⟩

end Proofs.Projective
