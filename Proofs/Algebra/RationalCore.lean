module

public import Realizations.Rational

@[expose] public section

/-!
# Proofs.Algebra.RationalCore (Layer 3 — Extrinsic `ReducedRational` & Cross-Multiplication)

Defines the extrinsic certified carrier `ReducedRational := { q : Rational // isReduced q = true }`,
proves `isReduced_mkNormalized`, `mkNormalized_cross_mul`, and `eq_iff_cross_mul` strictly
constructively (`0 Classical.choice`, pure Lean 4 `Init`), and equips `ReducedRational` with
its `ComputableField` instance and denominator-clearing arithmetic lemmas.
-/

namespace Proofs.Algebra.Rational

open Realizations Realizations.Rational

/-- Extrinsic certified rational carrier `{ q : Rational // Rational.isReduced q = true }`. -/
abbrev ReducedRational : Type := { q : Rational // Rational.isReduced q = true }

private theorem natAbs_ediv_of_dvd {n : Int} {g : Nat} (hg : 0 < g) (hdvd : g ∣ n.natAbs) :
    (n / (g : Int)).natAbs = n.natAbs / g := by
  have hInt := Int.ediv_mul_cancel (Int.ofNat_dvd_left.mpr hdvd)
  have hNat : (n / (g : Int)).natAbs * g = n.natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hInt
  exact Nat.eq_of_mul_eq_mul_right hg (hNat.trans (Nat.div_mul_cancel hdvd).symm)

/-- Every normalized fraction `mkNormalized n d` satisfies `isReduced = true`. -/
theorem isReduced_mkNormalized (n : Int) (d : Nat) :
    Rational.isReduced (Rational.mkNormalized n d) = true := by
  unfold Rational.mkNormalized
  cases h : (d == 0 || decide (n = 0))
  · simp only [Bool.false_eq_true, ↓reduceIte, Rational.isReduced, Bool.and_eq_true, decide_eq_true_eq]
    have hdPos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at h)
    have hgPos : 0 < Nat.gcd n.natAbs d := Nat.gcd_pos_of_pos_right n.natAbs hdPos
    have hAbs := natAbs_ediv_of_dvd hgPos (Nat.gcd_dvd_left n.natAbs d)
    refine ⟨Nat.div_gcd_pos_of_pos_right n.natAbs hdPos, ?_⟩
    rw [hAbs, Nat.gcd_div_gcd_div_gcd_of_pos_right hdPos]; rfl
  · simp only [↓reduceIte]; decide

/-- Denominator-clearing homomorphism for `mkNormalized` whenever `d ≠ 0`. -/
theorem mkNormalized_cross_mul (n : Int) (d : Nat) (hd : d ≠ 0) :
    (Rational.mkNormalized n d).num * (d : Int) = n * ((Rational.mkNormalized n d).den : Int) := by
  unfold Rational.mkNormalized
  cases h : (d == 0 || decide (n = 0))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let g := Nat.gcd n.natAbs d
    have hDivN : (g : Int) ∣ n := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left n.natAbs d)
    have hDivD : (d : Int) = ((d / g : Nat) : Int) * (g : Int) := by
      rw [← Int.natCast_mul, Nat.div_mul_cancel (Nat.gcd_dvd_right n.natAbs d)]
    calc (n / (g : Int)) * (d : Int)
        = (n / (g : Int)) * (((d / g : Nat) : Int) * (g : Int)) := by rw [hDivD]
      _ = ((n / (g : Int)) * (g : Int)) * ((d / g : Nat) : Int) := by ac_rfl
      _ = n * ((d / g : Nat) : Int) := by rw [Int.ediv_mul_cancel hDivN]
  · simp only [↓reduceIte]
    have hn : n = 0 := by
      cases Bool.or_eq_true_iff.mp h with
      | inl hd0 => exact absurd (Nat.eq_of_beq_eq_true hd0) hd
      | inr hn0 => exact of_decide_eq_true hn0
    simp [hn]

theorem reduced_den_pos (a : ReducedRational) : 0 < a.val.den :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp a.property).1

theorem den_ne_zero (a : ReducedRational) : (a.val.den : Int) ≠ 0 := fun h =>
  Nat.ne_of_gt (reduced_den_pos a) (Int.ofNat.inj h)

private theorem reduced_coprime (a : ReducedRational) : Nat.Coprime a.val.num.natAbs a.val.den :=
  Nat.eq_of_beq_eq_true ((Bool.and_eq_true _ _).mp a.property).2

/-- Cross-multiplication characterization of equality on `ReducedRational` (`0 Classical.choice`). -/
theorem eq_iff_cross_mul (a b : ReducedRational) :
    a = b ↔ a.val.num * (b.val.den : Int) = b.val.num * (a.val.den : Int) := by
  refine ⟨fun h => by rw [h], fun hCross => ?_⟩
  have hAbs : a.val.num.natAbs * b.val.den = b.val.num.natAbs * a.val.den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hCross
  have hDvd1 : a.val.den ∣ b.val.den :=
    (reduced_coprime a).symm.dvd_of_dvd_mul_left ⟨b.val.num.natAbs, by rw [hAbs, Nat.mul_comm]⟩
  have hDvd2 : b.val.den ∣ a.val.den :=
    (reduced_coprime b).symm.dvd_of_dvd_mul_left ⟨a.val.num.natAbs, by rw [← hAbs, Nat.mul_comm]⟩
  have hDen : a.val.den = b.val.den := Nat.dvd_antisymm hDvd1 hDvd2
  rw [hDen] at hCross
  have hNum : a.val.num = b.val.num := (Int.mul_eq_mul_right_iff (den_ne_zero b)).mp hCross
  apply Subtype.ext; cases ha : a.val; cases hb : b.val
  rw [ha, hb] at hNum hDen; cases hNum; cases hDen; rfl

instance : Inhabited ReducedRational := ⟨⟨Rational.zero, by decide⟩⟩
instance : Zero ReducedRational := ⟨⟨Rational.zero, by decide⟩⟩
instance : One ReducedRational := ⟨⟨Rational.one, by decide⟩⟩
instance : Add ReducedRational := ⟨fun a b => ⟨Rational.add a.val b.val, isReduced_mkNormalized _ _⟩⟩
instance : Mul ReducedRational := ⟨fun a b => ⟨Rational.mul a.val b.val, isReduced_mkNormalized _ _⟩⟩
instance : Neg ReducedRational := ⟨fun a => ⟨Rational.neg a.val, isReduced_mkNormalized _ _⟩⟩
instance : Sub ReducedRational := ⟨fun a b => ⟨Rational.sub a.val b.val, isReduced_mkNormalized _ _⟩⟩
instance : Div ReducedRational := ⟨fun a b => ⟨Rational.div a.val b.val, isReduced_mkNormalized _ _⟩⟩

theorem isReduced_inv (a : ReducedRational) : Rational.isReduced (Rational.inv a.val) = true := by
  unfold Rational.inv
  cases (decide (a.val.num = 0) || a.val.den == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    if h : a.val.num < 0 then simp only [h, ↓reduceIte]; exact isReduced_mkNormalized _ _
    else simp only [h, ↓reduceIte]; exact isReduced_mkNormalized _ _
  · simp only [↓reduceIte]; decide

instance : ComputableField ReducedRational where
  decEq := inferInstance
  inv a := ⟨Rational.inv a.val, isReduced_inv a⟩

theorem add_cross_mul (a b : ReducedRational) :
    (a + b).val.num * ((a.val.den : Int) * b.val.den) =
      (a.val.num * b.val.den + b.val.num * a.val.den) * (a + b).val.den := by
  have h := mkNormalized_cross_mul (a.val.num * b.val.den + b.val.num * a.val.den) (a.val.den * b.val.den)
    (Nat.mul_ne_zero (Nat.ne_of_gt (reduced_den_pos a)) (Nat.ne_of_gt (reduced_den_pos b)))
  rw [Int.natCast_mul] at h; exact h

theorem mul_cross_mul (a b : ReducedRational) :
    (a * b).val.num * ((a.val.den : Int) * b.val.den) = (a.val.num * b.val.num) * (a * b).val.den := by
  have h := mkNormalized_cross_mul (a.val.num * b.val.num) (a.val.den * b.val.den)
    (Nat.mul_ne_zero (Nat.ne_of_gt (reduced_den_pos a)) (Nat.ne_of_gt (reduced_den_pos b)))
  rw [Int.natCast_mul] at h; exact h

theorem neg_cross_mul (a : ReducedRational) :
    (-a).val.num * (a.val.den : Int) = (-a.val.num) * (-a).val.den :=
  mkNormalized_cross_mul (-a.val.num) a.val.den (Nat.ne_of_gt (reduced_den_pos a))

theorem inv_cross_mul (a : ReducedRational) (ha : a ≠ 0) :
    (ComputableField.inv a).val.num * a.val.num =
      (a.val.den : Int) * (ComputableField.inv a).val.den := by
  have hd : a.val.den ≠ 0 := Nat.ne_of_gt (reduced_den_pos a)
  have hn : a.val.num ≠ 0 := fun h0 =>
    ha ((eq_iff_cross_mul a 0).mpr (by change a.val.num * (1 : Int) = 0 * _; simp [h0]))
  have hCond : (decide (a.val.num = 0) || a.val.den == 0) = false := by
    have h1 : decide (a.val.num = 0) = false := decide_eq_false hn
    have h2 : (a.val.den == 0) = false := by
      cases hb : (a.val.den == 0) with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hb) hd
    simp [h1, h2]
  change (Rational.inv a.val).num * a.val.num = (a.val.den : Int) * (Rational.inv a.val).den
  unfold Rational.inv; rw [hCond]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hAbsNe : a.val.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  if hNeg : a.val.num < 0 then
    simp only [hNeg, ↓reduceIte]
    have hVal : a.val.num = -((a.val.num.natAbs : Int)) := by
      rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hNeg), Int.neg_neg]
    have hCm := mkNormalized_cross_mul (-(a.val.den : Int)) a.val.num.natAbs hAbsNe
    calc (Rational.mkNormalized (-(a.val.den : Int)) a.val.num.natAbs).num * a.val.num
        = _ * -(a.val.num.natAbs : Int) := congrArg _ hVal
      _ = -((Rational.mkNormalized (-(a.val.den : Int)) a.val.num.natAbs).num * (a.val.num.natAbs : Int)) := Int.mul_neg _ _
      _ = -(-(a.val.den : Int) * (Rational.mkNormalized (-(a.val.den : Int)) a.val.num.natAbs).den) := by rw [hCm]
      _ = (a.val.den : Int) * _ := by rw [Int.neg_mul, Int.neg_neg]
  else
    simp only [hNeg, ↓reduceIte]
    have hVal : a.val.num = (a.val.num.natAbs : Int) := (Int.natAbs_of_nonneg (Int.not_lt.mp hNeg)).symm
    exact (congrArg _ hVal).trans (mkNormalized_cross_mul (a.val.den : Int) a.val.num.natAbs hAbsNe)

end Proofs.Algebra.Rational
