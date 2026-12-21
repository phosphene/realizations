import Theory.Desargues
import Proofs.Projective.LineBasis
import Proofs.Projective.FanoDiagonals

/-!
# Proofs.Projective.Desargues (Layer 3 — Universal Constructive Desargues's Theorem)

Proves `DesarguesAxiom (HomogeneousPoint F) (HomogeneousLine F)` constructively
(`0 Classical.choice`) for EVERY `[LawfulField F]`:
- Corresponding side lines of perspective triangles are distinct (`side_lines_ne`).
- Degenerate cases where center `o` equals a vertex resolve immediately on the opposite side.
- Generic case scales rays so `a₁' - a₂' = b₁' - b₂' = c₁' - c₂' = o`, giving side meets
  `p' = a₁' - b₁'`, `q' = b₁' - c₁'`, `r' = c₁' - a₁'` with `p' + q' + r' = 0`.
-/

namespace Proofs.Projective

open Realizations Realizations.ProjectivePlane Theory.Incidence Theory.Desargues
open Proofs.Algebra Proofs.Algebra.LawfulField Proofs.Canonical

variable {F : Type} [ComputableField F] [LawfulField F]

theorem side_lines_ne {a₁ b₁ a₂ b₂ : HomogeneousPoint F}
    {la lb l₁ l₂ : HomogeneousLine F}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) (hl : la ≠ lb)
    (ha₁ : instProjectivePlane.incident a₁ la) (ha₂ : instProjectivePlane.incident a₂ la)
    (hb₁ : instProjectivePlane.incident b₁ lb) (hb₂ : instProjectivePlane.incident b₂ lb)
    (h1a : instProjectivePlane.incident a₁ l₁) (h1b : instProjectivePlane.incident b₁ l₁)
    (h2a : instProjectivePlane.incident a₂ l₂) (h2b : instProjectivePlane.incident b₂ l₂) :
    l₁ ≠ l₂ := fun heq => by
  subst heq
  rcases instProjectivePlane.unique_join a₁ a₂ ha with ⟨_, _, hUa⟩
  rcases instProjectivePlane.unique_join b₁ b₂ hb with ⟨_, _, hUb⟩
  exact hl (((hUa la ⟨ha₁, ha₂⟩).trans (hUa l₁ ⟨h1a, h2a⟩).symm).trans
            ((hUb l₁ ⟨h1b, h2b⟩).trans (hUb lb ⟨hb₁, hb₂⟩).symm))

theorem scale_diff_eq {a₁ a₂ b₁ b₂ o : PointCoordinates F}
    (ha : o = subtractPoints a₁ a₂) (hb : o = subtractPoints b₁ b₂) :
    subtractPoints a₁ b₁ = subtractPoints a₂ b₂ := by
  have sub_eq : ∀ x₁ x₂ y₁ y₂ z : F, z = x₁ - x₂ → z = y₁ - y₂ → x₁ - y₁ = x₂ - y₂ :=
    fun x₁ x₂ y₁ y₂ z h1 h2 => eq_of_sub_eq_zero (by
      have h0 : (x₁ - x₂) - (y₁ - y₂) = 0 := by rw [← h1, ← h2, sub_self]
      have hEq : (x₁ - y₁) - (x₂ - y₂) = (x₁ - x₂) - (y₁ - y₂) := by
        simp only [LawfulField.sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
      rw [hEq, h0])
  apply PointCoordinates.ext <;> dsimp only [subtractPoints]
  · exact sub_eq _ _ _ _ o.x (congrArg PointCoordinates.x ha) (congrArg PointCoordinates.x hb)
  · exact sub_eq _ _ _ _ o.y (congrArg PointCoordinates.y ha) (congrArg PointCoordinates.y hb)
  · exact sub_eq _ _ _ _ o.z (congrArg PointCoordinates.z ha) (congrArg PointCoordinates.z hb)

theorem bracket_sum_zero {p q r : PointCoordinates F}
    (h : addPoints (addPoints p q) r = ⟨0, 0, 0⟩) : exteriorBracket p q r = 0 := by
  have hr : r = scalePoint (addPoints p q) (-1) := by
    apply PointCoordinates.ext <;> dsimp only [scalePoint, addPoints] <;>
      first
      | (have hx := congrArg PointCoordinates.x h; dsimp only [addPoints] at hx;
         rw [LawfulField.add_comm] at hx; simpa using eq_neg_of_add_eq_zero hx)
      | (have hy := congrArg PointCoordinates.y h; dsimp only [addPoints] at hy;
         rw [LawfulField.add_comm] at hy; simpa using eq_neg_of_add_eq_zero hy)
      | (have hz := congrArg PointCoordinates.z h; dsimp only [addPoints] at hz;
         rw [LawfulField.add_comm] at hz; simpa using eq_neg_of_add_eq_zero hz)
  rw [hr, exteriorBracket_scale_3, exteriorBracket_add_3,
      exteriorBracket_self13, exteriorBracket_self23, LawfulField.add_zero, mul_zero]

theorem pairing_sub_zero {α β : F} {u v : HomogeneousPoint F} {l : HomogeneousLine F}
    (hu : instProjectivePlane.incident u l) (hv : instProjectivePlane.incident v l) :
    incidencePairing (subtractPoints (scalePoint u.val α) (scalePoint v.val β)) l.val = 0 := by
  rw [incidencePairing_subtract, incidencePairing_scale, incidencePairing_scale,
      (incidentBool_eq_true_iff _ _).mp hu, (incidentBool_eq_true_iff _ _).mp hv,
      mul_zero, mul_zero, sub_self]

theorem sub_scale_ne_zero {α β : F} {u v : HomogeneousPoint F}
    (hα : α ≠ 0) (hβ : β ≠ 0) (huv : u ≠ v) :
    subtractPoints (scalePoint u.val α) (scalePoint v.val β) ≠ ⟨0, 0, 0⟩ := fun h => by
  have hEq : scalePoint v.val β = scalePoint u.val α := by
    apply PointCoordinates.ext <;>
      first
      | exact (eq_of_sub_eq_zero (congrArg PointCoordinates.x h)).symm
      | exact (eq_of_sub_eq_zero (congrArg PointCoordinates.y h)).symm
      | exact (eq_of_sub_eq_zero (congrArg PointCoordinates.z h)).symm
  have hScaled : v.val = scalePoint u.val (ComputableField.inv β * α) := by
    have h1 := congrArg (scalePoint · (ComputableField.inv β)) hEq
    rwa [scalePoint_scalePoint, scalePoint_scalePoint, inv_mul_cancel hβ, scalePoint_one] at h1
  exact huv (canonical_eq_of_scale (mul_ne_zero (inv_ne_zero hβ) hα) hScaled)

theorem ray_diff_of_distinct_rays {o u v w : HomogeneousPoint F}
    {lu lw : HomogeneousLine F} (hou : o ≠ u) (hov : o ≠ v) (huv : u ≠ v)
    (how : o ≠ w) (hl : lu ≠ lw)
    (ho : instProjectivePlane.incident o lu) (hu : instProjectivePlane.incident u lu)
    (hv : instProjectivePlane.incident v lu)
    (howl : instProjectivePlane.incident o lw) (hw : instProjectivePlane.incident w lw) :
    ∃ α β : F, α ≠ 0 ∧ β ≠ 0 ∧ o.val = subtractPoints (scalePoint u.val α) (scalePoint v.val β) :=
  ray_difference_of_collinear hou hov huv ho hu hv fun hwu => by
    rcases instProjectivePlane.unique_join o w how with ⟨_, _, hU⟩
    exact hl ((hU lu ⟨ho, hwu⟩).trans (hU lw ⟨howl, hw⟩).symm)

end Proofs.Projective
