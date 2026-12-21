module

public import Proofs.Projective.Exterior
import Proofs.Algebra.FieldLemmas

public section

/-!
# Proofs.Projective.FanoDiagonals (Layer 3 — Diagonal Exterior Bracket Identity)

Purely multilinear identity supporting the constructive two-sided Fano characterization over
`[LawfulField F]`:
`diagonal_exteriorBracket`: `[αA+βB, αA+γC, βB+γC] = -((1+1)·α·β·γ·[A,B,C])`.
-/

namespace Proofs.Projective

open Realizations Realizations.ProjectivePlane
open Proofs.Algebra Proofs.Algebra.LawfulField

variable {F : Type} [ComputableField F] [LawfulField F]

/-- Multilinear determinant of the three closed-form quadrangle diagonal points. -/
theorem diagonal_exteriorBracket (α β γ : F) (a b c : PointCoordinates F) :
    exteriorBracket
      (addPoints (scalePoint a α) (scalePoint b β))
      (addPoints (scalePoint a α) (scalePoint c γ))
      (addPoints (scalePoint b β) (scalePoint c γ)) =
    -((1 + 1) * α * β * γ * exteriorBracket a b c) := by
  simp only [exteriorBracket_add_1, exteriorBracket_add_2, exteriorBracket_add_3,
    exteriorBracket_scale_1, exteriorBracket_scale_2, exteriorBracket_scale_3,
    exteriorBracket_self12, exteriorBracket_self23, exteriorBracket_self13,
    mul_zero, LawfulField.add_zero, zero_add]
  have hACB : exteriorBracket a c b = -(exteriorBracket a b c) := by
    rw [exteriorBracket_cyclic a c b, exteriorBracket_swap12, ← exteriorBracket_cyclic]
  have hBAC : exteriorBracket b a c = -(exteriorBracket a b c) := exteriorBracket_swap12 a b c
  rw [hACB, hBAC]; simp only [mul_neg]
  have h1 : β * (γ * (α * exteriorBracket a b c)) = α * β * γ * exteriorBracket a b c := by ac_rfl
  have h2 : γ * (α * (β * exteriorBracket a b c)) = α * β * γ * exteriorBracket a b c := by ac_rfl
  rw [h1, h2, ← neg_add, right_distrib, right_distrib, right_distrib, right_distrib,
      one_mul, LawfulField.mul_assoc, LawfulField.mul_assoc]

end Proofs.Projective
