module

public import Proofs.Projective.Pairing
import Proofs.Algebra.FieldLemmas

@[expose] public section

/-!
# Proofs.Projective.Exterior (Layer 3 — Alternating Trilinear Exterior Bracket)

Metric-free alternating trilinear form `exteriorBracket u v w = incidencePairing w (join u v)`
over `PointCoordinates F` for any constructive `[LawfulField F]` (zero `Classical.choice`).
-/

namespace Proofs.Projective

open Realizations
open Realizations.ProjectivePlane
open Proofs.Algebra
open Proofs.Algebra.LawfulField

variable {F : Type} [ComputableField F]

/-- Alternating trilinear exterior bracket `[u, v, w] = ⟨w, u ∧ v⟩ ∈ Λ³V ≅ F`. -/
def exteriorBracket (u v w : PointCoordinates F) : F :=
  incidencePairing w (join u v)

section Laws

variable [LawfulField F]

theorem exteriorBracket_cyclic (u v w : PointCoordinates F) :
    exteriorBracket u v w = exteriorBracket v w u := by
  unfold exteriorBracket incidencePairing join
  simp only [sub_mul]
  simp only [LawfulField.sub_eq_add_neg]
  have m : ∀ a b c : F, a * b * c = b * c * a := fun _ _ _ => by ac_rfl
  rw [m u.y v.z w.x, m u.z v.y w.x, m u.z v.x w.y, m u.x v.z w.y, m u.x v.y w.z, m u.y v.x w.z]
  ac_rfl

theorem exteriorBracket_swap12 (u v w : PointCoordinates F) :
    exteriorBracket v u w = -(exteriorBracket u v w) := by
  unfold exteriorBracket incidencePairing join
  rw [neg_add, neg_add, ← neg_mul, ← neg_mul, ← neg_mul, neg_sub, neg_sub, neg_sub]
  rw [LawfulField.mul_comm v.y u.z, LawfulField.mul_comm v.z u.y, LawfulField.mul_comm v.z u.x,
      LawfulField.mul_comm v.x u.z, LawfulField.mul_comm v.x u.y, LawfulField.mul_comm v.y u.x]

@[simp] theorem exteriorBracket_self12 (u w : PointCoordinates F) : exteriorBracket u u w = 0 := by
  unfold exteriorBracket incidencePairing join
  rw [LawfulField.mul_comm u.z u.y, LawfulField.mul_comm u.x u.z, LawfulField.mul_comm u.y u.x]
  simp

@[simp] theorem exteriorBracket_self23 (u w : PointCoordinates F) : exteriorBracket w u u = 0 := by
  rw [exteriorBracket_cyclic, exteriorBracket_self12]

@[simp] theorem exteriorBracket_self13 (u v : PointCoordinates F) : exteriorBracket u v u = 0 := by
  rw [exteriorBracket_cyclic, exteriorBracket_cyclic, exteriorBracket_self12]

@[simp] theorem exteriorBracket_zero_3 (u v : PointCoordinates F) :
    exteriorBracket u v ⟨0, 0, 0⟩ = 0 :=
  incidencePairing_zero_left (join u v)

@[simp] theorem exteriorBracket_zero_1 (v w : PointCoordinates F) :
    exteriorBracket ⟨0, 0, 0⟩ v w = 0 := by
  rw [exteriorBracket_cyclic, exteriorBracket_zero_3]

@[simp] theorem exteriorBracket_zero_2 (u w : PointCoordinates F) :
    exteriorBracket u ⟨0, 0, 0⟩ w = 0 := by
  rw [exteriorBracket_cyclic, exteriorBracket_cyclic, exteriorBracket_zero_3]

theorem exteriorBracket_add_3 (u v w₁ w₂ : PointCoordinates F) :
    exteriorBracket u v (addPoints w₁ w₂) = exteriorBracket u v w₁ + exteriorBracket u v w₂ :=
  incidencePairing_add w₁ w₂ (join u v)

theorem exteriorBracket_subtract_3 (u v w₁ w₂ : PointCoordinates F) :
    exteriorBracket u v (subtractPoints w₁ w₂) = exteriorBracket u v w₁ - exteriorBracket u v w₂ :=
  incidencePairing_subtract w₁ w₂ (join u v)

theorem exteriorBracket_scale_3 (u v w : PointCoordinates F) (s : F) :
    exteriorBracket u v (scalePoint w s) = s * exteriorBracket u v w :=
  incidencePairing_scale w s (join u v)

theorem exteriorBracket_add_1 (u₁ u₂ v w : PointCoordinates F) :
    exteriorBracket (addPoints u₁ u₂) v w = exteriorBracket u₁ v w + exteriorBracket u₂ v w := by
  rw [exteriorBracket_cyclic, exteriorBracket_cyclic u₁, exteriorBracket_cyclic u₂, exteriorBracket_add_3]

theorem exteriorBracket_scale_1 (u v w : PointCoordinates F) (s : F) :
    exteriorBracket (scalePoint u s) v w = s * exteriorBracket u v w := by
  rw [exteriorBracket_cyclic, exteriorBracket_scale_3, ← exteriorBracket_cyclic]

theorem exteriorBracket_add_2 (u v₁ v₂ w : PointCoordinates F) :
    exteriorBracket u (addPoints v₁ v₂) w = exteriorBracket u v₁ w + exteriorBracket u v₂ w := by
  rw [exteriorBracket_cyclic, exteriorBracket_cyclic, exteriorBracket_cyclic u v₁,
      exteriorBracket_cyclic v₁ w, exteriorBracket_cyclic u v₂, exteriorBracket_cyclic v₂ w,
      exteriorBracket_add_3]

theorem exteriorBracket_scale_2 (u v w : PointCoordinates F) (s : F) :
    exteriorBracket u (scalePoint v s) w = s * exteriorBracket u v w := by
  rw [exteriorBracket_cyclic, exteriorBracket_cyclic, exteriorBracket_scale_3,
      ← exteriorBracket_cyclic, ← exteriorBracket_cyclic]

theorem exteriorBracket_e1_e2_e3 :
    exteriorBracket (⟨1, 0, 0⟩ : PointCoordinates F) ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ = 1 := by
  unfold exteriorBracket incidencePairing join; simp

theorem exteriorBracket_e1_e2_u :
    exteriorBracket (⟨1, 0, 0⟩ : PointCoordinates F) ⟨0, 1, 0⟩ ⟨1, 1, 1⟩ = 1 := by
  unfold exteriorBracket incidencePairing join; simp

theorem exteriorBracket_e1_e3_u :
    exteriorBracket (⟨1, 0, 0⟩ : PointCoordinates F) ⟨0, 0, 1⟩ ⟨1, 1, 1⟩ = -(1 : F) := by
  unfold exteriorBracket incidencePairing join; simp

theorem exteriorBracket_e2_e3_u :
    exteriorBracket (⟨0, 1, 0⟩ : PointCoordinates F) ⟨0, 0, 1⟩ ⟨1, 1, 1⟩ = 1 := by
  unfold exteriorBracket incidencePairing join; simp

end Laws

end Proofs.Projective
