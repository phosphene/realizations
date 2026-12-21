module

public import Proofs.Projective.Exterior
import Proofs.Algebra.FieldLemmas

public section

/-!
# Proofs.Projective.PappusHelpers (Layer 3 — Projective Basis Identities for Pappus)

Purely algebraic (`0 Classical.choice`) coordinate linear-combination identities used by
`Proofs.Projective.Pappus.pappus_of_field` over any `[LawfulField F]`.
-/

namespace Proofs.Projective

open Realizations Realizations.ProjectivePlane
open Proofs.Algebra Proofs.Algebra.LawfulField

variable {F : Type} [ComputableField F] [LawfulField F]

theorem pappus_basis_comb (x y : F) (o a b : PointCoordinates F) :
    addPoints (scalePoint o (x * y)) (addPoints (scalePoint a y) (scalePoint b x)) =
      addPoints (scalePoint a y) (scalePoint (addPoints b (scalePoint o y)) x) ∧
    addPoints (scalePoint o (x * y)) (addPoints (scalePoint a y) (scalePoint b x)) =
      addPoints (scalePoint (addPoints a (scalePoint o x)) y) (scalePoint b x) := by
  constructor
  · apply PointCoordinates.ext <;> dsimp only [addPoints, scalePoint] <;>
      simp only [LawfulField.left_distrib, LawfulField.mul_assoc] <;> ac_rfl
  · apply PointCoordinates.ext <;> dsimp only [addPoints, scalePoint] <;>
      simp only [LawfulField.left_distrib, LawfulField.mul_assoc] <;>
      (have h : ∀ z : F, y * (x * z) = x * (y * z) := fun z => (by ac_rfl); rw [h]; ac_rfl)

theorem pappus_diff_comb (x₂ x₃ y₂ y₃ : F) (o a b : PointCoordinates F) :
    subtractPoints
      (addPoints (scalePoint o (x₃ * y₃)) (addPoints (scalePoint a y₃) (scalePoint b x₃)))
      (addPoints (scalePoint o (x₂ * y₂)) (addPoints (scalePoint a y₂) (scalePoint b x₂))) =
      addPoints (scalePoint (addPoints a (scalePoint o x₂)) (y₃ - y₂))
                (scalePoint (addPoints b (scalePoint o y₃)) (x₃ - x₂)) ∧
    subtractPoints
      (addPoints (scalePoint o (x₃ * y₃)) (addPoints (scalePoint a y₃) (scalePoint b x₃)))
      (addPoints (scalePoint o (x₂ * y₂)) (addPoints (scalePoint a y₂) (scalePoint b x₂))) =
      addPoints (scalePoint (addPoints a (scalePoint o x₃)) (y₃ - y₂))
                (scalePoint (addPoints b (scalePoint o y₂)) (x₃ - x₂)) := by
  have hId1 : ∀ u v s t : F, (u * v - s * t) = (v - t) * s + (u - s) * v := fun u v s t => by
    simp only [sub_mul]; simp only [LawfulField.sub_eq_add_neg]
    have hCancel : -(s * v) + v * s = 0 := by rw [LawfulField.mul_comm v s, neg_add_cancel]
    have hRe : (v * s + -(t * s)) + (u * v + -(s * v)) = (u * v + -(t * s)) + (-(s * v) + v * s) := by ac_rfl
    rw [hRe, hCancel, LawfulField.add_zero, LawfulField.mul_comm t s]
  have hId2 : ∀ u v s t : F, (u * v - s * t) = (v - t) * u + (u - s) * t := fun u v s t => by
    simp only [sub_mul]; simp only [LawfulField.sub_eq_add_neg]
    have hCancel : -(t * u) + u * t = 0 := by rw [LawfulField.mul_comm u t, neg_add_cancel]
    have hRe : (v * u + -(t * u)) + (u * t + -(s * t)) = (v * u + -(s * t)) + (-(t * u) + u * t) := by ac_rfl
    rw [hRe, hCancel, LawfulField.add_zero, LawfulField.mul_comm v u]
  have hCoord : ∀ c₁ c₂ d₁ d₂ e₁ e₂ ox ax bx : F,
      (c₁ * ox + (d₁ * ax + e₁ * bx)) - (c₂ * ox + (d₂ * ax + e₂ * bx)) =
      (c₁ - c₂) * ox + ((d₁ - d₂) * ax + (e₁ - e₂) * bx) := fun c₁ c₂ d₁ d₂ e₁ e₂ ox ax bx => by
    simp only [sub_mul]; simp only [LawfulField.sub_eq_add_neg, neg_add]; ac_rfl
  constructor
  · apply PointCoordinates.ext <;> dsimp only [subtractPoints, addPoints, scalePoint] <;>
      (rw [hCoord, LawfulField.left_distrib, LawfulField.left_distrib, ← LawfulField.mul_assoc,
           ← LawfulField.mul_assoc, hId1 x₃ y₃ x₂ y₂, right_distrib]; ac_rfl)
  · apply PointCoordinates.ext <;> dsimp only [subtractPoints, addPoints, scalePoint] <;>
      (rw [hCoord, LawfulField.left_distrib, LawfulField.left_distrib, ← LawfulField.mul_assoc,
           ← LawfulField.mul_assoc, hId2 x₃ y₃ x₂ y₂, right_distrib]; ac_rfl)

theorem basis_nonzero {o a b : PointCoordinates F} {c₁ c₂ c₃ : F}
    (hDet : exteriorBracket o a b ≠ 0) (hc₃ : c₃ ≠ 0) :
    addPoints (scalePoint o c₁) (addPoints (scalePoint a c₂) (scalePoint b c₃)) ≠ ⟨0, 0, 0⟩ := fun h => by
  have h0 := congrArg (exteriorBracket o a) h
  rw [exteriorBracket_add_3, exteriorBracket_add_3, exteriorBracket_scale_3, exteriorBracket_scale_3,
      exteriorBracket_scale_3, exteriorBracket_self13, exteriorBracket_self23, mul_zero, mul_zero,
      zero_add, zero_add] at h0
  have hZ : exteriorBracket o a ⟨0, 0, 0⟩ = 0 := incidencePairing_zero_left (join o a)
  exact mul_ne_zero hc₃ hDet (h0.trans hZ)

end Proofs.Projective
