module

public import Theory.Incidence
public import Proofs.Moulton.Warp
import Proofs.Algebra.LawfulField
import Proofs.Algebra.FieldLemmas
import Proofs.Algebra.Rational

public section

/-!
# Proofs.Moulton.JoinMeet (Layer 3 — Sub-Layer P2 Affine Join & Sloped Meet Uniqueness)

Proves the two core algebraic engines of Moulton's plane constructively (`0 Classical.choice`):
- `unique_join_affine_lt`: unique sloped line through `(x₁, y₁)` and `(x₂, y₂)` when `x₁ < x₂`.
- `unique_meet_sloped_ne`: unique intersection abscissa of two non-parallel sloped lines.
-/

namespace Proofs.Moulton

open Realizations Theory.Incidence
open Proofs.Algebra Proofs.Algebra.LawfulField Proofs.Algebra.Rational Proofs.Algebra.RationalOrder

theorem sub_add_cancel_q (a b : ReducedRational) : a - b + b = a := by
  rw [LawfulField.sub_eq_add_neg, LawfulField.add_assoc, neg_add_cancel, LawfulField.add_zero]

private theorem add_sub_add_right (a b c : ReducedRational) : (a + c) - (b + c) = a - b := by
  simp only [LawfulField.sub_eq_add_neg, neg_add]
  have h : (a + c) + (-b + -c) = (a + -b) + (c + -c) := by ac_rfl
  rw [h, LawfulField.add_neg_cancel, LawfulField.add_zero]

private theorem add_sub_add_left (a b c : ReducedRational) : (c + a) - (c + b) = a - b := by
  rw [LawfulField.add_comm c a, LawfulField.add_comm c b, add_sub_add_right]

private theorem lin_eval_right (m u₁ u₂ y₁ y₂ : ReducedRational) (hu : u₂ - u₁ ≠ 0)
    (hm : m = (y₂ - y₁) / (u₂ - u₁)) : m * u₂ + (y₁ - m * u₁) = y₂ := by
  have h1 : m * u₂ + (y₁ - m * u₁) = m * (u₂ - u₁) + y₁ := by
    rw [mul_sub]; simp only [LawfulField.sub_eq_add_neg]; ac_rfl
  rw [h1, hm, LawfulField.div_eq_mul_inv, LawfulField.mul_assoc, inv_mul_cancel hu,
      LawfulField.mul_one, sub_add_cancel_q]

private theorem lin_unique (u₁ u₂ y₁ y₂ m' b' : ReducedRational) (hu : u₂ - u₁ ≠ 0)
    (h1 : y₁ = m' * u₁ + b') (h2 : y₂ = m' * u₂ + b') :
    m' = (y₂ - y₁) / (u₂ - u₁) ∧ b' = y₁ - ((y₂ - y₁) / (u₂ - u₁)) * u₁ := by
  have hDiff : y₂ - y₁ = m' * (u₂ - u₁) := by rw [h1, h2, add_sub_add_right, mul_sub]
  have hmEq : m' = (y₂ - y₁) / (u₂ - u₁) := by
    rw [hDiff, LawfulField.div_eq_mul_inv, LawfulField.mul_assoc,
        LawfulField.mul_inv_cancel _ hu, LawfulField.mul_one]
  have hbEq : b' = y₁ - ((y₂ - y₁) / (u₂ - u₁)) * u₁ := by
    rw [← hmEq, h1, LawfulField.add_comm (m' * u₁), LawfulField.sub_eq_add_neg,
        LawfulField.add_assoc, LawfulField.add_neg_cancel, LawfulField.add_zero]
  exact ⟨hmEq, hbEq⟩

/-- Unique sloped Moulton line joining `(x₁, y₁)` and `(x₂, y₂)` whenever `x₁ < x₂`. -/
theorem unique_join_affine_lt {x₁ y₁ x₂ y₂ : ReducedRational} (hx : ratLt x₁ x₂) :
    ExistsUnique (fun mb : ReducedRational × ReducedRational =>
      y₁ = evalQ mb.1 mb.2 x₁ ∧ y₂ = evalQ mb.1 mb.2 x₂) := by
  have hdx : ratLt 0 (x₂ - x₁) := (ratSub_pos_iff x₁ x₂).mpr hx
  have hdp : ratLt 0 (psiQ x₂ - psiQ x₁) := (ratSub_pos_iff _ _).mpr (psiQ_strictMono hx)
  if hy : ratLe y₁ y₂ then
    let m := (y₂ - y₁) / (x₂ - x₁); let b := y₁ - m * x₁
    have hm : ¬ ratLt m 0 := by
      have hdy : ratLe 0 (y₂ - y₁) := by
        rcases (ratLe_iff_lt_or_eq y₁ y₂).mp hy with hlt | rfl
        · exact Int.le_of_lt ((ratSub_pos_iff y₁ y₂).mpr hlt)
        · rw [sub_self]; exact Int.le_refl _
      exact (ratNot_lt_iff_le m 0).mpr (by
        rw [show m = (y₂ - y₁) * ComputableField.inv (x₂ - x₁) from LawfulField.div_eq_mul_inv _ _]
        exact ratMul_nonneg_of_nonneg_of_pos hdy (ratInv_pos_of_pos hdx))
    refine ⟨(m, b), ⟨by rw [evalQ_eq_psi]; simp only [hm, ↓reduceIte, b]; rw [LawfulField.add_comm, sub_add_cancel_q],
      by rw [evalQ_eq_psi]; simp only [hm, ↓reduceIte, b]; exact (lin_eval_right m x₁ x₂ y₁ y₂ (ratLt_ne hdx).symm rfl).symm⟩, ?_⟩
    rintro ⟨m', b'⟩ ⟨h1, h2⟩
    have hm' : ¬ ratLt m' 0 := fun hNeg => by
      rw [evalQ_eq_psi] at h1 h2; simp only [hNeg, ↓reduceIte] at h1 h2
      have hSub : ratLt 0 (y₁ - y₂) := by
        rw [h1, h2, add_sub_add_right]; exact (ratSub_pos_iff _ _).mpr (ratLt_mul_neg hNeg (psiQ_strictMono hx))
      exact ratLt_irrefl y₁ (ratLt_of_le_of_lt hy ((ratSub_pos_iff y₂ y₁).mp hSub))
    rw [evalQ_eq_psi] at h1 h2; simp only [hm', ↓reduceIte] at h1 h2
    obtain ⟨hmEq, hbEq⟩ := lin_unique x₁ x₂ y₁ y₂ m' b' (ratLt_ne hdx).symm h1 h2
    exact Prod.ext hmEq hbEq
  else
    have hyLt : ratLt y₂ y₁ := (ratNot_le_iff_lt y₁ y₂).mp hy
    let m := (y₂ - y₁) / (psiQ x₂ - psiQ x₁); let b := y₁ - m * psiQ x₁
    have hm : ratLt m 0 := by
      rw [show m = (y₂ - y₁) * ComputableField.inv (psiQ x₂ - psiQ x₁) from LawfulField.div_eq_mul_inv _ _]
      exact ratMul_neg_of_neg_of_pos (ratSub_neg_of_lt hyLt) (ratInv_pos_of_pos hdp)
    refine ⟨(m, b), ⟨by rw [evalQ_eq_psi]; simp only [hm, ↓reduceIte, b]; rw [LawfulField.add_comm, sub_add_cancel_q],
      by rw [evalQ_eq_psi]; simp only [hm, ↓reduceIte, b]; exact (lin_eval_right m _ _ y₁ y₂ (ratLt_ne hdp).symm rfl).symm⟩, ?_⟩
    rintro ⟨m', b'⟩ ⟨h1, h2⟩
    have hm' : ratLt m' 0 := Decidable.byContradiction fun hGe => by
      rw [evalQ_eq_psi] at h1 h2; simp only [hGe, ↓reduceIte] at h1 h2
      have hDiff : y₂ - y₁ = m' * (x₂ - x₁) := by rw [h1, h2, add_sub_add_right, mul_sub]
      have hNn := hDiff ▸ ratMul_nonneg_of_nonneg_of_pos ((ratNot_lt_iff_le m' 0).mp hGe) hdx
      exact (ratNot_le_iff_lt 0 (y₂ - y₁)).mpr (ratSub_neg_of_lt hyLt) hNn
    rw [evalQ_eq_psi] at h1 h2; simp only [hm', ↓reduceIte] at h1 h2
    obtain ⟨hmEq, hbEq⟩ := lin_unique (psiQ x₁) (psiQ x₂) y₁ y₂ m' b' (ratLt_ne hdp).symm h1 h2
    exact Prod.ext hmEq hbEq

private theorem eq_of_lin_meet {a₁ a₂ b₁ b₂ x : ReducedRational} (hne : a₁ - a₂ ≠ 0) :
    a₁ * x + b₁ = a₂ * x + b₂ ↔ x = (b₂ - b₁) / (a₁ - a₂) := by
  constructor
  · intro h
    have h1 : (a₁ - a₂) * x = b₂ - b₁ := by
      have h0 := congrArg (· - (a₂ * x + b₁)) h
      rw [add_sub_add_right, add_sub_add_left] at h0; rwa [sub_mul]
    rw [← h1, LawfulField.div_eq_mul_inv, LawfulField.mul_comm (a₁ - a₂), LawfulField.mul_assoc,
        LawfulField.mul_inv_cancel _ hne, LawfulField.mul_one]
  · intro hx
    have h1 : (a₁ - a₂) * x = b₂ - b₁ := by
      rw [hx, LawfulField.div_eq_mul_inv, LawfulField.mul_comm (a₁ - a₂), LawfulField.mul_assoc,
          inv_mul_cancel hne, LawfulField.mul_one]
    have h2 := congrArg (· + (a₂ * x + b₁)) h1
    rw [sub_mul] at h2
    have eL : (a₁ * x - a₂ * x) + (a₂ * x + b₁) = a₁ * x + b₁ := by
      rw [← LawfulField.add_assoc, sub_add_cancel_q]
    have eR : (b₂ - b₁) + (a₂ * x + b₁) = a₂ * x + b₂ := by
      rw [LawfulField.add_comm (a₂ * x) b₁, ← LawfulField.add_assoc, sub_add_cancel_q, LawfulField.add_comm]
    rwa [eL, eR] at h2

/-- Unique affine intersection abscissa of two non-parallel sloped Moulton lines (`m₁ ≠ m₂`). -/
theorem unique_meet_sloped_ne {m₁ b₁ m₂ b₂ : ReducedRational} (hm : m₁ ≠ m₂) :
    ExistsUnique (fun x : ReducedRational => evalQ m₁ b₁ x = evalQ m₂ b₂ x) := by
  let sL := m₁ - m₂; let sR := chiQ m₁ - chiQ m₂; let d := b₂ - b₁
  have hSame : (ratLt 0 sL ∧ ratLt 0 sR) ∨ (ratLt sL 0 ∧ ratLt sR 0) := by
    rcases ratLt_trichotomy m₁ m₂ with hlt | heq | hgt
    · exact Or.inr ⟨ratSub_neg_of_lt hlt, ratSub_neg_of_lt (chiQ_strictMono hlt)⟩
    · exact absurd heq hm
    · exact Or.inl ⟨(ratSub_pos_iff m₂ m₁).mpr hgt, (ratSub_pos_iff _ _).mpr (chiQ_strictMono hgt)⟩
  have hsL : sL ≠ 0 := by rcases hSame with ⟨h, _⟩ | ⟨h, _⟩; exact (ratLt_ne h).symm; exact ratLt_ne h
  have hsR : sR ≠ 0 := by rcases hSame with ⟨_, h⟩ | ⟨_, h⟩; exact (ratLt_ne h).symm; exact ratLt_ne h
  have hSign := ratDiv_pos_iff_same_sign (d := d) hSame
  if hPos : ratLt 0 (d / sL) then
    have hPosR : ratLt 0 (d / sR) := hSign.mp hPos
    refine ⟨d / sR, by dsimp only; rw [evalQ_eq_chi, evalQ_eq_chi]; simp only [hPosR, ↓reduceIte]; exact (eq_of_lin_meet hsR).mpr rfl, ?_⟩
    intro x hx; rw [evalQ_eq_chi, evalQ_eq_chi] at hx
    if hxp : ratLt 0 x then simp only [hxp, ↓reduceIte] at hx; exact (eq_of_lin_meet hsR).mp hx
    else simp only [hxp, ↓reduceIte] at hx; exact absurd (((eq_of_lin_meet hsL).mp hx) ▸ hPos) hxp
  else
    refine ⟨d / sL, by dsimp only; rw [evalQ_eq_chi, evalQ_eq_chi]; simp only [hPos, ↓reduceIte]; exact (eq_of_lin_meet hsL).mpr rfl, ?_⟩
    intro x hx; rw [evalQ_eq_chi, evalQ_eq_chi] at hx
    if hxp : ratLt 0 x then simp only [hxp, ↓reduceIte] at hx; exact absurd (hSign.mpr (((eq_of_lin_meet hsR).mp hx) ▸ hxp)) hPos
    else simp only [hxp, ↓reduceIte] at hx; exact (eq_of_lin_meet hsL).mp hx

end Proofs.Moulton
