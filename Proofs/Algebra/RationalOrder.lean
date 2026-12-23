module

public import Proofs.Algebra.RationalCore
import Proofs.Algebra.Rational
import Proofs.Algebra.FieldLemmas

@[expose] public section

/-!
# Proofs.Algebra.RationalOrder (Layer 3 — Constructive Order on `ReducedRational`)

Strictly constructive (`0 Classical.choice`, pure Lean 4 `Init`) total order `<` / `≤` on
`ReducedRational` bridged directly to `Realizations.Rational.{ltBool, leBool}`, together
with ordered-field compatibility lemmas for piecewise-linear Moulton geometry.
-/

namespace Proofs.Algebra.RationalOrder

open Realizations Realizations.Rational
open Proofs.Algebra Proofs.Algebra.LawfulField Proofs.Algebra.Rational

/-- Strict rational order `a < b` via cross-multiplication over positive denominators. -/
def ratLt (a b : ReducedRational) : Prop :=
  a.val.num * (b.val.den : Int) < b.val.num * (a.val.den : Int)

/-- Non-strict rational order `a ≤ b` via cross-multiplication over positive denominators. -/
def ratLe (a b : ReducedRational) : Prop :=
  a.val.num * (b.val.den : Int) ≤ b.val.num * (a.val.den : Int)

instance (a b : ReducedRational) : Decidable (ratLt a b) := inferInstanceAs (Decidable (_ < _))
instance (a b : ReducedRational) : Decidable (ratLe a b) := inferInstanceAs (Decidable (_ ≤ _))

theorem ltBool_eq_true_iff (a b : ReducedRational) :
    Rational.ltBool a.val b.val = true ↔ ratLt a b := Iff.of_eq decide_eq_true_eq

theorem leBool_eq_true_iff (a b : ReducedRational) :
    Rational.leBool a.val b.val = true ↔ ratLe a b := Iff.of_eq decide_eq_true_eq

theorem den_int_pos (a : ReducedRational) : (0 : Int) < (a.val.den : Int) :=
  Int.ofNat_lt.mpr (reduced_den_pos a)

private theorem int_pos_of_mul_pos_left {x y : Int} (hxy : 0 < x * y) (hy : 0 < y) : 0 < x :=
  Decidable.byContradiction fun hx =>
    Int.not_lt.mpr (Int.mul_nonpos_of_nonpos_of_nonneg (Int.not_lt.mp hx) (Int.le_of_lt hy)) hxy

theorem ratLt_zero_iff (a : ReducedRational) : ratLt a 0 ↔ a.val.num < 0 := by
  unfold ratLt; change a.val.num * (1 : Int) < 0 * (a.val.den : Int) ↔ _; rw [Int.mul_one, Int.zero_mul]

theorem zero_ratLt_iff (a : ReducedRational) : ratLt 0 a ↔ 0 < a.val.num := by
  unfold ratLt; change (0 : Int) * (a.val.den : Int) < a.val.num * (1 : Int) ↔ _; rw [Int.mul_one, Int.zero_mul]

theorem ratLe_zero_iff (a : ReducedRational) : ratLe a 0 ↔ a.val.num ≤ 0 := by
  unfold ratLe; change a.val.num * (1 : Int) ≤ 0 * (a.val.den : Int) ↔ _; rw [Int.mul_one, Int.zero_mul]

theorem zero_ratLe_iff (a : ReducedRational) : ratLe 0 a ↔ 0 ≤ a.val.num := by
  unfold ratLe; change (0 : Int) * (a.val.den : Int) ≤ a.val.num * (1 : Int) ↔ _; rw [Int.mul_one, Int.zero_mul]

theorem ratLt_irrefl (a : ReducedRational) : ¬ ratLt a a := Int.lt_irrefl _
theorem ratLt_ne {a b : ReducedRational} (h : ratLt a b) : a ≠ b := fun heq => ratLt_irrefl a (heq ▸ h)
theorem ratLt_asymm {a b : ReducedRational} (h : ratLt a b) : ¬ ratLt b a := Int.lt_asymm h
theorem ratNot_lt_iff_le (a b : ReducedRational) : ¬ ratLt a b ↔ ratLe b a := Int.not_lt
theorem ratNot_le_iff_lt (a b : ReducedRational) : ¬ ratLe a b ↔ ratLt b a := Int.not_le

theorem ratLt_of_lt_of_le {a b c : ReducedRational} (h1 : ratLt a b) (h2 : ratLe b c) : ratLt a c := by
  unfold ratLt ratLe at *
  have m1 := Int.mul_lt_mul_of_pos_right h1 (den_int_pos c)
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (den_int_pos a))
  have hTrans : (a.val.num * c.val.den) * b.val.den < (c.val.num * a.val.den) * b.val.den := by
    have e1 : (a.val.num * c.val.den) * b.val.den = a.val.num * b.val.den * c.val.den := by ac_rfl
    have e2 : b.val.num * a.val.den * c.val.den = b.val.num * c.val.den * a.val.den := by ac_rfl
    have e3 : c.val.num * b.val.den * a.val.den = (c.val.num * a.val.den) * b.val.den := by ac_rfl
    rw [e1, ← e3]; exact Int.lt_of_lt_of_le (e2 ▸ m1) m2
  exact Int.lt_of_mul_lt_mul_right hTrans (Int.le_of_lt (den_int_pos b))

theorem ratLt_trans {a b c : ReducedRational} (h1 : ratLt a b) (h2 : ratLt b c) : ratLt a c :=
  ratLt_of_lt_of_le h1 (Int.le_of_lt h2)

theorem ratLt_trichotomy (a b : ReducedRational) : ratLt a b ∨ a = b ∨ ratLt b a := by
  rcases Int.lt_trichotomy (a.val.num * b.val.den) (b.val.num * a.val.den) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ((eq_iff_cross_mul a b).mpr h))
  · exact Or.inr (Or.inr h)

theorem ratLe_iff_lt_or_eq (a b : ReducedRational) : ratLe a b ↔ ratLt a b ∨ a = b := by
  rw [eq_iff_cross_mul]; exact Int.le_iff_lt_or_eq

theorem ratSub_pos_iff (a b : ReducedRational) : ratLt 0 (b - a) ↔ ratLt a b := by
  rw [zero_ratLt_iff]; unfold ratLt
  have h1 : (b - a).val.num * ((b.val.den : Int) * (-a).val.den) =
      (b.val.num * (-a).val.den + (-a).val.num * b.val.den) * (b - a).val.den := add_cross_mul b (-a)
  have hNeg := neg_cross_mul a
  have hMul : (b - a).val.num * ((b.val.den : Int) * (-a).val.den * a.val.den) =
      (b.val.num * a.val.den - a.val.num * b.val.den) * ((b - a).val.den * (-a).val.den) := by
    calc (b - a).val.num * ((b.val.den : Int) * (-a).val.den * a.val.den)
        = ((b - a).val.num * ((b.val.den : Int) * (-a).val.den)) * a.val.den := by ac_rfl
      _ = (b.val.num * (-a).val.den + (-a).val.num * b.val.den) * (b - a).val.den * a.val.den := by rw [h1]
      _ = (b.val.num * a.val.den * (-a).val.den + ((-a).val.num * a.val.den) * b.val.den) * (b - a).val.den := by
          simp only [Int.add_mul]; ac_rfl
      _ = (b.val.num * a.val.den * (-a).val.den + (-a.val.num * (-a).val.den) * b.val.den) * (b - a).val.den := by
          rw [hNeg]
      _ = (b.val.num * a.val.den - a.val.num * b.val.den) * ((b - a).val.den * (-a).val.den) := by
          simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul]; ac_rfl
  have hpL := Int.mul_pos (Int.mul_pos (den_int_pos b) (den_int_pos (-a))) (den_int_pos a)
  have hpR := Int.mul_pos (den_int_pos (b - a)) (den_int_pos (-a))
  exact ⟨fun hPos => Int.sub_pos.mp (int_pos_of_mul_pos_left (hMul ▸ Int.mul_pos hPos hpL) hpR),
         fun hLt => int_pos_of_mul_pos_left (hMul.symm ▸ Int.mul_pos (Int.sub_pos.mpr hLt) hpR) hpL⟩

theorem ratMul_pos_of_pos_of_pos {a b : ReducedRational} (ha : ratLt 0 a) (hb : ratLt 0 b) :
    ratLt 0 (a * b) := by
  rw [zero_ratLt_iff] at ha hb ⊢
  have h := mul_cross_mul a b
  exact int_pos_of_mul_pos_left (h.symm ▸ Int.mul_pos (Int.mul_pos ha hb) (den_int_pos (a * b)))
    (Int.mul_pos (den_int_pos a) (den_int_pos b))

theorem ratMul_neg_of_neg_of_pos {a b : ReducedRational} (ha : ratLt a 0) (hb : ratLt 0 b) :
    ratLt (a * b) 0 := by
  rw [ratLt_zero_iff] at ha ⊢; rw [zero_ratLt_iff] at hb
  have h := mul_cross_mul a b
  have hNeg : (a * b).val.num * ((a.val.den : Int) * b.val.den) < 0 :=
    h.symm ▸ Int.mul_neg_of_neg_of_pos (Int.mul_neg_of_neg_of_pos ha hb) (den_int_pos (a * b))
  have hp := Int.mul_pos (den_int_pos a) (den_int_pos b)
  exact Decidable.byContradiction fun hGe =>
    Int.not_lt.mpr (Int.mul_nonneg (Int.not_lt.mp hGe) (Int.le_of_lt hp)) hNeg

theorem ratMul_nonneg_of_nonneg_of_pos {a b : ReducedRational} (ha : ratLe 0 a) (hb : ratLt 0 b) :
    ratLe 0 (a * b) := by
  rcases (ratLe_iff_lt_or_eq 0 a).mp ha with hPos | hZero
  · exact Int.le_of_lt (ratMul_pos_of_pos_of_pos hPos hb)
  · rw [← hZero, zero_mul]; exact Int.le_refl _

theorem ratInv_pos_of_pos {a : ReducedRational} (ha : ratLt 0 a) : ratLt 0 (ComputableField.inv a) := by
  have h := inv_cross_mul a (ratLt_ne ha).symm
  rw [zero_ratLt_iff] at ha ⊢
  exact int_pos_of_mul_pos_left (h.symm ▸ Int.mul_pos (den_int_pos a) (den_int_pos (ComputableField.inv a))) ha

theorem ratInv_neg_of_neg {a : ReducedRational} (ha : ratLt a 0) : ratLt (ComputableField.inv a) 0 := by
  have h := inv_cross_mul a (ratLt_ne ha)
  rw [ratLt_zero_iff] at ha ⊢
  have hPos : 0 < (ComputableField.inv a).val.num * a.val.num :=
    h.symm ▸ Int.mul_pos (den_int_pos a) (den_int_pos (ComputableField.inv a))
  exact Decidable.byContradiction fun hGe =>
    Int.not_lt.mpr (Int.mul_nonpos_of_nonneg_of_nonpos (Int.not_lt.mp hGe) (Int.le_of_lt ha)) hPos

theorem ratTwo_pos : ratLt 0 (1 + 1 : ReducedRational) := by decide

end Proofs.Algebra.RationalOrder
