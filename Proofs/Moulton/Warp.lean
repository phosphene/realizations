module

public import Theory.Incidence
public import Proofs.Algebra.RationalCore
public import Proofs.Algebra.RationalOrder
import Proofs.Algebra.LawfulField
import Proofs.Algebra.FieldLemmas
import Proofs.Algebra.Rational

public section

/-!
# Proofs.Moulton.Warp (Layer 3 — Sub-Layer P1 Monotone Warps & Carrier for ℳ(ℚ))

Defines the certified Moulton carrier (`MoultonPointQ`, `MoultonLineQ`, `moultonIncidenceQ`)
over `ReducedRational`, the two strictly increasing piecewise-linear warps `psiQ` and `chiQ`,
and ordered-field sign helpers strictly constructively (`0 Classical.choice`, pure `Init`).
-/

namespace Proofs.Moulton

open Realizations Theory.Incidence
open Proofs.Algebra Proofs.Algebra.LawfulField Proofs.Algebra.Rational Proofs.Algebra.RationalOrder

inductive MoultonPointQ where
  | affine (x y : ReducedRational)
  | idealSlope (m : ReducedRational)
  | idealVertical
  deriving DecidableEq

inductive MoultonLineQ where
  | sloped (m b : ReducedRational)
  | vertical (c : ReducedRational)
  | lineAtInfinity
  deriving DecidableEq

/-- Certified rational constant `2 = 1 + 1` matching `Realizations.Moulton`. -/
@[expose] def twoQ : ReducedRational := ⟨(2 : Rational), by decide⟩

@[expose] def psiQ (x : ReducedRational) : ReducedRational :=
  if ratLt 0 x then twoQ * x else x

@[expose] def chiQ (m : ReducedRational) : ReducedRational :=
  if ratLt m 0 then twoQ * m else m

@[expose] def evalQ (m b x : ReducedRational) : ReducedRational :=
  (if ratLt m 0 ∧ ratLt 0 x then twoQ * m else m) * x + b

@[expose] def moultonIncQ : MoultonPointQ → MoultonLineQ → Prop
  | .affine x y,    .sloped m b     => y = evalQ m b x
  | .affine x _,    .vertical c     => x = c
  | .affine _ _,    .lineAtInfinity => False
  | .idealSlope m', .sloped m _     => m' = m
  | .idealSlope _,  .vertical _     => False
  | .idealSlope _,  .lineAtInfinity => True
  | .idealVertical, .sloped _ _     => False
  | .idealVertical, .vertical _     => True
  | .idealVertical, .lineAtInfinity => True

abbrev moultonIncidenceQ : IncidenceStructure where
  Point := MoultonPointQ
  Line := MoultonLineQ
  incident := moultonIncQ

theorem twoQ_eq : twoQ = (1 + 1 : ReducedRational) := by decide
theorem twoQ_pos : ratLt 0 twoQ := twoQ_eq ▸ ratTwo_pos

theorem evalQ_eq_psi (m b x : ReducedRational) :
    evalQ m b x = (if ratLt m 0 then m * psiQ x else m * x) + b := by
  unfold evalQ psiQ
  if hm : ratLt m 0 then
    if hx : ratLt 0 x then
      simp only [hm, hx, and_self, ↓reduceIte]; rw [LawfulField.mul_comm twoQ m, LawfulField.mul_assoc]
    else simp only [hm, hx, and_false, ↓reduceIte]
  else simp only [hm, false_and, ↓reduceIte]

theorem evalQ_eq_chi (m b x : ReducedRational) :
    evalQ m b x = (if ratLt 0 x then chiQ m * x else m * x) + b := by
  unfold evalQ chiQ
  if hx : ratLt 0 x then
    if hm : ratLt m 0 then simp only [hm, hx, and_self, ↓reduceIte]
    else simp only [hm, hx, false_and, ↓reduceIte]
  else simp only [hx, and_false, ↓reduceIte]

theorem ratSub_neg_of_lt {a b : ReducedRational} (hab : ratLt a b) : ratLt (a - b) 0 := by
  have h := (ratSub_pos_iff a b).mpr hab
  have hEq : a - b = -(b - a) := by
    simp only [LawfulField.sub_eq_add_neg, neg_add, neg_neg, LawfulField.add_comm]
  rw [hEq]; exact (ratSub_pos_iff _ 0).mp (by rw [zero_sub, neg_neg]; exact h)

theorem ratLt_mul_pos {a b c : ReducedRational} (hc : ratLt 0 c) (hab : ratLt a b) :
    ratLt (c * a) (c * b) := by
  rw [← ratSub_pos_iff, ← mul_sub]
  exact ratMul_pos_of_pos_of_pos hc ((ratSub_pos_iff a b).mpr hab)

theorem ratLt_mul_neg {a b c : ReducedRational} (hc : ratLt c 0) (hab : ratLt a b) :
    ratLt (c * b) (c * a) := by
  have hNeg := ratMul_neg_of_neg_of_pos hc ((ratSub_pos_iff a b).mpr hab)
  have hEq : c * a - c * b = 0 - c * (b - a) := by
    rw [mul_sub, zero_sub, LawfulField.sub_eq_add_neg, LawfulField.sub_eq_add_neg, neg_add, neg_neg, LawfulField.add_comm]
  exact (ratSub_pos_iff (c * b) (c * a)).mp (hEq ▸ (ratSub_pos_iff _ 0).mpr hNeg)

theorem ratLt_of_le_of_lt {a b c : ReducedRational} (h1 : ratLe a b) (h2 : ratLt b c) : ratLt a c := by
  rcases (ratLe_iff_lt_or_eq a b).mp h1 with hlt | rfl
  · exact ratLt_trans hlt h2
  · exact h2

private theorem psiQ_strictMono_of_nonpos {a b : ReducedRational}
    (ha : ¬ ratLt 0 a) (hab : ratLt a b) : ratLt (psiQ a) (psiQ b) := by
  unfold psiQ
  simp only [ha, ↓reduceIte]
  if hb : ratLt 0 b then
    simp only [hb, ↓reduceIte]
    exact ratLt_of_le_of_lt ((ratNot_lt_iff_le 0 a).mp ha) (ratMul_pos_of_pos_of_pos twoQ_pos hb)
  else
    simp only [hb, ↓reduceIte]
    exact hab

theorem psiQ_strictMono {a b : ReducedRational} (hab : ratLt a b) : ratLt (psiQ a) (psiQ b) := by
  if ha : ratLt 0 a then
    have hb : ratLt 0 b := ratLt_trans ha hab
    unfold psiQ
    simp only [ha, hb, ↓reduceIte]
    exact ratLt_mul_pos twoQ_pos hab
  else
    exact psiQ_strictMono_of_nonpos ha hab

private theorem chiQ_strictMono_of_nonneg {a b : ReducedRational}
    (hb : ¬ ratLt b 0) (hab : ratLt a b) : ratLt (chiQ a) (chiQ b) := by
  unfold chiQ
  simp only [hb, ↓reduceIte]
  if ha : ratLt a 0 then
    simp only [ha, ↓reduceIte]
    have h2a : ratLt (twoQ * a) 0 := by
      rw [LawfulField.mul_comm]
      exact ratMul_neg_of_neg_of_pos ha twoQ_pos
    exact ratLt_of_lt_of_le h2a ((ratNot_lt_iff_le b 0).mp hb)
  else
    simp only [ha, ↓reduceIte]
    exact hab

theorem chiQ_strictMono {a b : ReducedRational} (hab : ratLt a b) : ratLt (chiQ a) (chiQ b) := by
  if hb : ratLt b 0 then
    have ha : ratLt a 0 := ratLt_trans hab hb
    unfold chiQ
    simp only [ha, hb, ↓reduceIte]
    exact ratLt_mul_pos twoQ_pos hab
  else
    exact chiQ_strictMono_of_nonneg hb hab

theorem ratDiv_pos_iff_same_sign {d s₁ s₂ : ReducedRational}
    (hSame : (ratLt 0 s₁ ∧ ratLt 0 s₂) ∨ (ratLt s₁ 0 ∧ ratLt s₂ 0)) :
    ratLt 0 (d / s₁) ↔ ratLt 0 (d / s₂) := by
  have hNegPos : ∀ x y : ReducedRational, ratLt x 0 → ratLt y 0 → ratLt 0 (x * y) := fun x y hx hy => by
    have hnx : ratLt 0 (-x) := by have h := (ratSub_pos_iff x 0).mpr hx; rwa [zero_sub] at h
    have hny : ratLt 0 (-y) := by have h := (ratSub_pos_iff y 0).mpr hy; rwa [zero_sub] at h
    have h := ratMul_pos_of_pos_of_pos hnx hny; rwa [neg_mul, mul_neg, neg_neg] at h
  have posCase : ∀ s : ReducedRational, ratLt 0 s → (ratLt 0 (d / s) ↔ ratLt 0 d) := fun s hs => by
    rw [LawfulField.div_eq_mul_inv]
    refine ⟨fun h => ?_, fun hd => ratMul_pos_of_pos_of_pos hd (ratInv_pos_of_pos hs)⟩
    have h1 := ratMul_pos_of_pos_of_pos h hs
    rwa [LawfulField.mul_assoc, inv_mul_cancel (ratLt_ne hs).symm, LawfulField.mul_one] at h1
  have negCase : ∀ s : ReducedRational, ratLt s 0 → (ratLt 0 (d / s) ↔ ratLt d 0) := fun s hs => by
    rw [LawfulField.div_eq_mul_inv]
    refine ⟨fun h => ?_, fun hd => hNegPos d (ComputableField.inv s) hd (ratInv_neg_of_neg hs)⟩
    have h1 := ratMul_neg_of_neg_of_pos hs h
    rwa [LawfulField.mul_comm s, LawfulField.mul_assoc, inv_mul_cancel (ratLt_ne hs), LawfulField.mul_one] at h1
  rcases hSame with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (posCase s₁ h1).trans (posCase s₂ h2).symm
  · exact (negCase s₁ h1).trans (negCase s₂ h2).symm

end Proofs.Moulton
