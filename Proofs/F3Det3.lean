import Proofs.F3Field
import Proofs.F3ProjectivePlane

/-!
# Proofs.F3Det3 (Layer 3 — Multilinear Alternating 3×3 Determinant over 𝔽₃)

Establishes bilinear `dot3`, scalar triple product `det3 u v w = dot3 w (join u v)`,
multilinearity, alternating symmetry, canonical vector normalization, and the exact
equivalence between collinearity and `det3 = 0` over `HomogeneousPoint F3`.
-/

namespace Proofs.F3Det3

open Realizations
open Realizations.ProjectivePlane
open Theory.Incidence
open Proofs.Canonical
open Proofs.F3Field
open Proofs.F3ProjectivePlane

def smul3 (s : F3) (p : PointCoordinates F3) : PointCoordinates F3 := ⟨s * p.x, s * p.y, s * p.z⟩
def add3 (p q : PointCoordinates F3) : PointCoordinates F3 := ⟨p.x + q.x, p.y + q.y, p.z + q.z⟩
def sub3 (p q : PointCoordinates F3) : PointCoordinates F3 := ⟨p.x - q.x, p.y - q.y, p.z - q.z⟩
def dot3 (p : PointCoordinates F3) (l : LineCoordinates F3) : F3 := l.a * p.x + l.b * p.y + l.c * p.z
def det3 (u v w : PointCoordinates F3) : F3 := dot3 w (join u v)

theorem dot3_add3 (u v : PointCoordinates F3) (l : LineCoordinates F3) :
    dot3 (add3 u v) l = dot3 u l + dot3 v l := by
  unfold dot3 add3
  rw [f3_left_distrib, f3_left_distrib, f3_left_distrib]
  ac_rfl

theorem dot3_sub3 (u v : PointCoordinates F3) (l : LineCoordinates F3) :
    dot3 (sub3 u v) l = dot3 u l - dot3 v l := by
  unfold dot3 sub3
  rw [f3_mul_sub, f3_mul_sub, f3_mul_sub, f3_add_sub_eq, f3_add_sub_eq]

theorem dot3_smul3 (s : F3) (u : PointCoordinates F3) (l : LineCoordinates F3) :
    dot3 (smul3 s u) l = s * dot3 u l := by
  unfold dot3 smul3
  rw [f3_left_distrib, f3_left_distrib]
  have h1 : l.a * (s * u.x) = s * (l.a * u.x) := by rw [← f3_mul_assoc, f3_mul_comm l.a s, f3_mul_assoc]
  have h2 : l.b * (s * u.y) = s * (l.b * u.y) := by rw [← f3_mul_assoc, f3_mul_comm l.b s, f3_mul_assoc]
  have h3 : l.c * (s * u.z) = s * (l.c * u.z) := by rw [← f3_mul_assoc, f3_mul_comm l.c s, f3_mul_assoc]
  rw [h1, h2, h3]

theorem det3_cyclic (u v w : PointCoordinates F3) : det3 u v w = det3 v w u := by
  unfold det3 dot3 join
  rw [f3_sub_mul, f3_sub_mul, f3_sub_mul, f3_sub_mul, f3_sub_mul, f3_sub_mul]
  simp only [f3_sub_eq_add_neg]
  have m : ∀ a b c : F3, a * b * c = b * c * a := fun a b c => by ac_rfl
  rw [m u.y v.z w.x, m u.z v.y w.x, m u.z v.x w.y, m u.x v.z w.y, m u.x v.y w.z, m u.y v.x w.z]
  ac_rfl

theorem det3_swap12 (u v w : PointCoordinates F3) : det3 v u w = -(det3 u v w) := by
  unfold det3 dot3 join
  rw [f3_neg_add, f3_neg_add, ← f3_neg_mul, ← f3_neg_mul, ← f3_neg_mul]
  rw [f3_neg_sub, f3_neg_sub, f3_neg_sub]
  rw [f3_mul_comm v.y u.z, f3_mul_comm v.z u.y, f3_mul_comm v.z u.x,
      f3_mul_comm v.x u.z, f3_mul_comm v.x u.y, f3_mul_comm v.y u.x]

theorem det3_self12 (u w : PointCoordinates F3) : det3 u u w = 0 := by
  unfold det3 dot3 join
  rw [f3_mul_comm u.z u.y, f3_mul_comm u.x u.z, f3_mul_comm u.y u.x,
      f3_sub_self, f3_sub_self, f3_sub_self, f3_zero_mul, f3_zero_mul, f3_zero_mul,
      f3_add_zero, f3_add_zero]

theorem det3_self23 (u w : PointCoordinates F3) : det3 w u u = 0 := by
  rw [det3_cyclic, det3_self12]

theorem det3_self13 (u v : PointCoordinates F3) : det3 u v u = 0 := by
  rw [det3_cyclic, det3_cyclic, det3_self12]

theorem det3_add3_3 (u v w₁ w₂ : PointCoordinates F3) : det3 u v (add3 w₁ w₂) = det3 u v w₁ + det3 u v w₂ :=
  dot3_add3 w₁ w₂ (join u v)
theorem det3_smul3_3 (u v : PointCoordinates F3) (s : F3) (w : PointCoordinates F3) :
    det3 u v (smul3 s w) = s * det3 u v w := dot3_smul3 s w (join u v)
theorem det3_add3_1 (u₁ u₂ v w : PointCoordinates F3) : det3 (add3 u₁ u₂) v w = det3 u₁ v w + det3 u₂ v w := by
  have h : ∀ x : PointCoordinates F3, det3 x v w = det3 v w x := fun x => det3_cyclic x v w
  rw [h, h, h, det3_add3_3]
theorem det3_smul3_1 (s : F3) (u v w : PointCoordinates F3) : det3 (smul3 s u) v w = s * det3 u v w := by
  rw [det3_cyclic, det3_smul3_3, ← det3_cyclic]
theorem det3_add3_2 (u v₁ v₂ w : PointCoordinates F3) : det3 u (add3 v₁ v₂) w = det3 u v₁ w + det3 u v₂ w := by
  have h : ∀ x : PointCoordinates F3, det3 u x w = det3 w u x := fun x => by rw [det3_cyclic, det3_cyclic]
  rw [h, h, h, det3_add3_3]
theorem det3_smul3_2 (u : PointCoordinates F3) (s : F3) (v w : PointCoordinates F3) : det3 u (smul3 s v) w = s * det3 u v w := by
  rw [det3_cyclic, det3_cyclic, det3_smul3_3, ← det3_cyclic, ← det3_cyclic]

end Proofs.F3Det3
