import Theory.Pappus
import Proofs.Projective.LineBasis
import Proofs.Projective.FanoDiagonals

/-!
# Proofs.Projective.PappusHelpers (Layer 3 — Projective Basis Lemmas for Pappus's Theorem)

Constructive (`0 Classical.choice`) projective basis & linear-combination identities used by
`Proofs.Projective.Pappus.pappus_of_field` over any `[LawfulField F]`.
-/

namespace Proofs.Projective

open Realizations Realizations.ProjectivePlane Theory.Incidence Theory.Pappus
open Proofs.Algebra Proofs.Algebra.LawfulField Proofs.Canonical

variable {F : Type} [ComputableField F] [LawfulField F]

theorem line_coord_of_collinear {o u v w : HomogeneousPoint F} {l : HomogeneousLine F}
    (hou : o ≠ u) (hov : o ≠ v) (huv : u ≠ v)
    (ho : instProjectivePlane.incident o l) (hu : instProjectivePlane.incident u l)
    (hv : instProjectivePlane.incident v l) (hw : ¬ instProjectivePlane.incident w l) :
    ∃ s x : F, s ≠ 0 ∧ x ≠ 0 ∧ scalePoint v.val s = addPoints u.val (scalePoint o.val x) := by
  rcases ray_difference_of_collinear hou hov huv ho hu hv hw with ⟨α, β, hα, hβ, hEq⟩
  let invα := ComputableField.inv α
  refine ⟨invα * β, -(invα), mul_ne_zero (inv_ne_zero hα) hβ, neg_ne_zero (inv_ne_zero hα), ?_⟩
  have h1 := congrArg (scalePoint · invα) hEq
  have solve : ∀ a b c : F, c = a - b → b = a + -c := fun a b c h =>
    eq_of_sub_eq_zero (by
      rw [h]; simp only [LawfulField.sub_eq_add_neg, neg_add, neg_neg]
      have : b + (-a + (a + -b)) = (-a + a) + (b + -b) := by ac_rfl
      rw [this, neg_add_cancel, LawfulField.add_neg_cancel, LawfulField.add_zero])
  apply PointCoordinates.ext <;> dsimp only [scalePoint, addPoints]
  · have hx := congrArg PointCoordinates.x h1; dsimp only [scalePoint, subtractPoints] at hx
    rw [mul_sub, ← LawfulField.mul_assoc, inv_mul_cancel hα, one_mul, ← LawfulField.mul_assoc] at hx
    simpa only [neg_mul] using solve _ _ _ hx
  · have hy := congrArg PointCoordinates.y h1; dsimp only [scalePoint, subtractPoints] at hy
    rw [mul_sub, ← LawfulField.mul_assoc, inv_mul_cancel hα, one_mul, ← LawfulField.mul_assoc] at hy
    simpa only [neg_mul] using solve _ _ _ hy
  · have hz := congrArg PointCoordinates.z h1; dsimp only [scalePoint, subtractPoints] at hz
    rw [mul_sub, ← LawfulField.mul_assoc, inv_mul_cancel hα, one_mul, ← LawfulField.mul_assoc] at hz
    simpa only [neg_mul] using solve _ _ _ hz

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
