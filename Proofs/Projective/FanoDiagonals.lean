import Theory.Configurations
import Proofs.Projective.Plane

/-!
# Proofs.Projective.FanoDiagonals (Layer 3 — Diagonal Bracket & Meet Scaling Lemmas)

Helper lemmas supporting the constructive two-sided Fano characterization over `[LawfulField F]`:
- `diagonal_exteriorBracket`: `[αA+βB, αA+γC, βB+γC] = -((1+1)·α·β·γ·[A,B,C])`
- `scale_diag_of_meet` & `pairing_comb_zero`
-/

namespace Proofs.Projective

open Realizations Realizations.ProjectivePlane Theory.Incidence Theory.Configurations
open Proofs.Algebra Proofs.Algebra.LawfulField Proofs.Canonical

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

theorem scale_diag_of_meet {v : PointCoordinates F} {x : HomogeneousPoint F}
    {l₁ l₂ : HomogeneousLine F} (hv : v ≠ ⟨0, 0, 0⟩) (hlne : l₁ ≠ l₂)
    (h1 : incidencePairing v l₁.val = 0) (h2 : incidencePairing v l₂.val = 0)
    (hx1 : instProjectivePlane.incident x l₁) (hx2 : instProjectivePlane.incident x l₂) :
    ∃ s : F, s ≠ 0 ∧ v = scalePoint x.val s := by
  rcases exists_canonical_of_ne_zero hv with ⟨u, s, hs, hEq⟩
  have hu1 : instProjectivePlane.incident u l₁ :=
    (incidentBool_eq_true_iff _ _).mpr ((mul_eq_zero (by rw [← incidencePairing_scale, ← hEq]; exact h1)).resolve_left hs)
  have hu2 : instProjectivePlane.incident u l₂ :=
    (incidentBool_eq_true_iff _ _).mpr ((mul_eq_zero (by rw [← incidencePairing_scale, ← hEq]; exact h2)).resolve_left hs)
  rcases instProjectivePlane.unique_meet l₁ l₂ hlne with ⟨_, _, hUniq⟩
  exact ⟨s, hs, ((hUniq u ⟨hu1, hu2⟩).trans (hUniq x ⟨hx1, hx2⟩).symm) ▸ hEq⟩

theorem pairing_comb_zero {α β : F} {u v : HomogeneousPoint F} {l : HomogeneousLine F}
    (hu : instProjectivePlane.incident u l) (hv : instProjectivePlane.incident v l) :
    incidencePairing (addPoints (scalePoint u.val α) (scalePoint v.val β)) l.val = 0 := by
  rw [incidencePairing_add, incidencePairing_scale, incidencePairing_scale,
      (incidentBool_eq_true_iff _ _).mp hu, (incidentBool_eq_true_iff _ _).mp hv,
      mul_zero, mul_zero, LawfulField.add_zero]

end Proofs.Projective
