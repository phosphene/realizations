module

public import Proofs.Projective.Pairing
import Proofs.Algebra.FieldLemmas

public section

/-!
# Proofs.Projective.Contraction (Layer 3 — Grassmann Interior Contraction & Skew Symmetry)

Proves the metric-free Grassmann interior contraction `ι_l (u ∧ v) = ⟨u, l⟩•v - ⟨v, l⟩•u`
and skew-symmetry of `meet` constructively over any `[LawfulField F]` (zero `Classical.choice`).
-/

namespace Proofs.Projective

open Realizations
open Realizations.ProjectivePlane
open Proofs.Algebra
open Proofs.Algebra.LawfulField

variable {F : Type} [ComputableField F] [LawfulField F]

private theorem contraction_coord (la lb lc ux uy uz vx vy vz : F) :
    (uz * vx - ux * vz) * lc - (ux * vy - uy * vx) * lb =
    (la * ux + lb * uy + lc * uz) * vx - (la * vx + lb * vy + lc * vz) * ux := by
  simp only [sub_mul, right_distrib]
  simp only [LawfulField.sub_eq_add_neg, neg_add, neg_neg]
  have t1 : la * ux * vx + -(la * vx * ux) = 0 := by
    have : la * vx * ux = la * ux * vx := by ac_rfl
    rw [this, LawfulField.add_neg_cancel]
  have h1 : lb * uy * vx = uy * vx * lb := by ac_rfl
  have h2 : lc * uz * vx = uz * vx * lc := by ac_rfl
  have h3 : lb * vy * ux = ux * vy * lb := by ac_rfl
  have h4 : lc * vz * ux = ux * vz * lc := by ac_rfl
  have hR : (la * ux * vx + lb * uy * vx + lc * uz * vx) +
      (-(la * vx * ux) + -(lb * vy * ux) + -(lc * vz * ux)) =
      (la * ux * vx + -(la * vx * ux)) +
      ((lc * uz * vx + -(lc * vz * ux)) + (-(lb * vy * ux) + lb * uy * vx)) := by ac_rfl
  rw [hR, t1, zero_add, h1, h2, h3, h4]

/-- **Grassmann Interior Contraction:** `ι_l (u ∧ v) = ⟨u, l⟩•v - ⟨v, l⟩•u`. -/
theorem grassmann_contraction (u v : PointCoordinates F) (l : LineCoordinates F) :
    meet (join u v) l =
      subtractPoints (scalePoint v (incidencePairing u l)) (scalePoint u (incidencePairing v l)) := by
  apply PointCoordinates.ext <;> unfold meet join subtractPoints scalePoint incidencePairing
  · simpa only [LawfulField.mul_comm _ v.x, LawfulField.mul_comm _ u.x] using
      contraction_coord l.a l.b l.c u.x u.y u.z v.x v.y v.z
  · have h := contraction_coord l.b l.c l.a u.y u.z u.x v.y v.z v.x
    have ha : l.b * u.y + l.c * u.z + l.a * u.x = l.a * u.x + l.b * u.y + l.c * u.z := by ac_rfl
    have hb : l.b * v.y + l.c * v.z + l.a * v.x = l.a * v.x + l.b * v.y + l.c * v.z := by ac_rfl
    rw [ha, hb] at h; simpa only [LawfulField.mul_comm _ v.y, LawfulField.mul_comm _ u.y] using h
  · have h := contraction_coord l.c l.a l.b u.z u.x u.y v.z v.x v.y
    have ha : l.c * u.z + l.a * u.x + l.b * u.y = l.a * u.x + l.b * u.y + l.c * u.z := by ac_rfl
    have hb : l.c * v.z + l.a * v.x + l.b * v.y = l.a * v.x + l.b * v.y + l.c * v.z := by ac_rfl
    rw [ha, hb] at h; simpa only [LawfulField.mul_comm _ v.z, LawfulField.mul_comm _ u.z] using h

/-- Skew-symmetry of the dual exterior product `meet`. -/
theorem meet_skew (l m : LineCoordinates F) :
    addPoints (meet l m) (meet m l) = ⟨0, 0, 0⟩ := by
  have cancel : ∀ a b : F, (a - b) + (b - a) = 0 := fun a b => by
    rw [LawfulField.sub_eq_add_neg, LawfulField.sub_eq_add_neg]
    have : (a + -b) + (b + -a) = (a + -a) + (-b + b) := by ac_rfl
    rw [this, LawfulField.add_neg_cancel, neg_add_cancel, LawfulField.add_zero]
  apply PointCoordinates.ext <;> unfold addPoints meet
  · rw [LawfulField.mul_comm m.b l.c, LawfulField.mul_comm m.c l.b]; exact cancel _ _
  · rw [LawfulField.mul_comm m.c l.a, LawfulField.mul_comm m.a l.c]; exact cancel _ _
  · rw [LawfulField.mul_comm m.a l.b, LawfulField.mul_comm m.b l.a]; exact cancel _ _

end Proofs.Projective
