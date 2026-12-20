import Proofs.F3Collinear

/-!
# Proofs.F3Cramer (Layer 3 — Projective Cramer Identity & Diagonal Determinant over 𝔽₃)

Proves:
1. `cramer_f3`: `Δ•D = α•A + β•B + γ•C` via `instProjectivePlaneF3.unique_meet`.
2. `det3_diagonals_f3`: `det3 (αA+βB) (αA+γC) (βB+γC) = α·β·γ·det3 A B C` in 𝔽₃.
-/

namespace Proofs.F3Cramer

open Realizations Realizations.ProjectivePlane Theory.Incidence
open Proofs.Canonical Proofs.F3Field Proofs.F3ProjectivePlane Proofs.F3Det3 Proofs.F3Collinear

/-- Projective Cramer identity in 𝔽₃³: proved constructively via `instProjectivePlaneF3.unique_meet`. -/
theorem cramer_f3 {a b c d : HomogeneousPoint F3} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hABC : ¬ @collinear (HomogeneousPoint F3) (HomogeneousLine F3) _ a b c) :
    let Δ := det3 a.val b.val c.val
    let α := det3 d.val b.val c.val
    let β := det3 a.val d.val c.val
    let γ := det3 a.val b.val d.val
    smul3 Δ d.val = add3 (smul3 α a.val) (add3 (smul3 β b.val) (smul3 γ c.val)) := by
  intro Δ α β γ
  let rhs := add3 (smul3 α a.val) (add3 (smul3 β b.val) (smul3 γ c.val))
  let v := sub3 (smul3 Δ d.val) rhs
  have hv0 : v = ⟨0, 0, 0⟩ := by
    by_cases h : v = ⟨0, 0, 0⟩
    · exact h
    · exfalso
      rcases exists_canonical_of_ne_zero h with ⟨V, s, hs, hVs⟩
      have hSub : ∀ u w : PointCoordinates F3, det3 u w v = Δ * det3 u w d.val -
          (α * det3 u w a.val + (β * det3 u w b.val + γ * det3 u w c.val)) := fun u w => by
        unfold v rhs det3
        rw [dot3_sub3, dot3_smul3, dot3_add3, dot3_add3, dot3_smul3, dot3_smul3, dot3_smul3]
      have hBCv : det3 b.val c.val v = 0 := by
        rw [hSub, det3_self13, det3_self23, f3_mul_zero, f3_mul_zero, f3_add_zero, f3_add_zero,
            det3_cyclic b.val c.val d.val, det3_cyclic c.val d.val b.val,
            det3_cyclic b.val c.val a.val, det3_cyclic c.val a.val b.val, f3_mul_comm Δ α, f3_sub_self]
      have hCAv : det3 c.val a.val v = 0 := by
        rw [hSub, det3_self13, det3_self23, f3_mul_zero, f3_mul_zero, f3_add_zero, f3_zero_add,
            det3_cyclic c.val a.val d.val, det3_cyclic c.val a.val b.val, f3_mul_comm Δ β, f3_sub_self]
      have hABv : det3 a.val b.val v = 0 := by
        rw [hSub, det3_self13, det3_self23, f3_mul_zero, f3_mul_zero, f3_zero_add, f3_zero_add,
            f3_mul_comm Δ γ, f3_sub_self]
      have hZeroOfScale : ∀ u w : PointCoordinates F3, det3 u w v = 0 → det3 u w V.val = 0 := fun u w hz =>
        (f3_mul_eq_zero (by rwa [hVs, det3_smul3_3] at hz)).resolve_left hs
      have hVBC : @collinear (HomogeneousPoint F3) (HomogeneousLine F3) _ b c V := by
        by_cases hc : @collinear (HomogeneousPoint F3) (HomogeneousLine F3) _ b c V; · exact hc
        · exact absurd (hZeroOfScale b.val c.val hBCv) (det3_ne_zero_of_not_collinear hbc hc)
      have hVCA : @collinear (HomogeneousPoint F3) (HomogeneousLine F3) _ c a V := by
        by_cases hc : @collinear (HomogeneousPoint F3) (HomogeneousLine F3) _ c a V; · exact hc
        · exact absurd (hZeroOfScale c.val a.val hCAv) (det3_ne_zero_of_not_collinear hca hc)
      have hVAB : @collinear (HomogeneousPoint F3) (HomogeneousLine F3) _ a b V := by
        by_cases hc : @collinear (HomogeneousPoint F3) (HomogeneousLine F3) _ a b V; · exact hc
        · exact absurd (hZeroOfScale a.val b.val hABv) (det3_ne_zero_of_not_collinear hab hc)
      rcases hVBC with ⟨l1, h1b, h1c, h1V⟩; rcases hVCA with ⟨l2, h2c, h2a, h2V⟩
      have hl12 : l1 ≠ l2 := fun heq => hABC ⟨l1, heq ▸ h2a, h1b, h1c⟩
      rcases instProjectivePlaneF3.unique_meet l1 l2 hl12 with ⟨_, _, hUniq⟩
      have hVC : V = c := (hUniq V ⟨h1V, h2V⟩).trans (hUniq c ⟨h1c, h2c⟩).symm
      exact hABC (hVC ▸ hVAB)
  have eqOfSub : ∀ x y : F3, x - y = 0 → x = y := fun x y h => by
    cases x <;> cases y <;> first | rfl | cases h
  have ptExt : ∀ p q : PointCoordinates F3, p.x = q.x → p.y = q.y → p.z = q.z → p = q := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl rfl; rfl
  exact ptExt _ _ (eqOfSub _ _ (congrArg PointCoordinates.x hv0))
    (eqOfSub _ _ (congrArg PointCoordinates.y hv0)) (eqOfSub _ _ (congrArg PointCoordinates.z hv0))

/-- Multilinear determinant of the three closed-form diagonal points in 𝔽₃ (`-2 ≡ 1 mod 3`). -/
theorem det3_diagonals_f3 (α β γ : F3) (A B C : PointCoordinates F3) :
    det3 (add3 (smul3 α A) (smul3 β B)) (add3 (smul3 α A) (smul3 γ C)) (add3 (smul3 β B) (smul3 γ C)) =
    α * β * γ * det3 A B C := by
  simp only [det3_add3_1, det3_add3_2, det3_add3_3, det3_smul3_1, det3_smul3_2, det3_smul3_3,
    det3_self12, det3_self23, det3_self13, f3_mul_zero, f3_add_zero, f3_zero_add]
  have hACB : det3 A C B = -(det3 A B C) := by rw [det3_cyclic A C B, det3_swap12, ← det3_cyclic]
  have hBAC : det3 B A C = -(det3 A B C) := det3_swap12 A B C
  rw [hACB, hBAC, f3_mul_neg, f3_mul_neg, f3_mul_neg, f3_mul_neg, f3_mul_neg, f3_mul_neg]
  have h1 : β * (γ * (α * det3 A B C)) = α * β * γ * det3 A B C := by ac_rfl
  have h2 : γ * (α * (β * det3 A B C)) = α * β * γ * det3 A B C := by ac_rfl
  rw [h1, h2, f3_neg_self_add]

end Proofs.F3Cramer
