module

public import Proofs.Algebra.LawfulField
public import Proofs.Algebra.RationalCore

@[expose] public section

/-!
# Proofs.Algebra.Rational (Layer 3 — Constructive `LawfulField ReducedRational`)

Certifies `LawfulField ReducedRational` strictly constructively (`0 Classical.choice`,
pure Lean 4 `Init`) via the fraction-representation invariant `Rep x n d := x.num * d = n * x.den`.
Every field law reduces in a few lines to integer ring identities.
-/

namespace Proofs.Algebra.Rational

open Realizations
open Proofs.Algebra

/-- Fraction representation predicate: `x` equals `n / d` (for nonzero integer `d`). -/
private def Rep (x : ReducedRational) (n d : Int) : Prop :=
  x.val.num * d = n * x.val.den

private theorem rep_self (a : ReducedRational) : Rep a a.val.num a.val.den := rfl

private theorem rep_scale {x : ReducedRational} {n d : Int} (k : Int) (h : Rep x n d) :
    Rep x (k * n) (k * d) := by
  unfold Rep at *
  calc x.val.num * (k * d) = k * (x.val.num * d) := by ac_rfl
    _ = k * (n * x.val.den) := by rw [h]
    _ = (k * n) * x.val.den := by ac_rfl

private theorem rep_add {a b : ReducedRational} {n₁ d₁ n₂ d₂ : Int}
    (ha : Rep a n₁ d₁) (hb : Rep b n₂ d₂) :
    Rep (a + b) (n₁ * d₂ + n₂ * d₁) (d₁ * d₂) := by
  unfold Rep at *
  have hDen : ((a.val.den : Int) * b.val.den) ≠ 0 := Int.mul_ne_zero (den_ne_zero a) (den_ne_zero b)
  apply (Int.mul_eq_mul_right_iff hDen).mp
  calc (a + b).val.num * (d₁ * d₂) * ((a.val.den : Int) * b.val.den)
      = ((a + b).val.num * ((a.val.den : Int) * b.val.den)) * (d₁ * d₂) := by ac_rfl
    _ = ((a.val.num * b.val.den + b.val.num * a.val.den) * (a + b).val.den) * (d₁ * d₂) := by
        rw [add_cross_mul]
    _ = ((a.val.num * d₁) * (b.val.den * d₂) + (b.val.num * d₂) * (a.val.den * d₁)) *
          (a + b).val.den := by simp only [Int.add_mul]; ac_rfl
    _ = ((n₁ * a.val.den) * (b.val.den * d₂) + (n₂ * b.val.den) * (a.val.den * d₁)) *
          (a + b).val.den := by rw [ha, hb]
    _ = (n₁ * d₂ + n₂ * d₁) * (a + b).val.den * ((a.val.den : Int) * b.val.den) := by
        simp only [Int.add_mul]; ac_rfl

private theorem rep_mul {a b : ReducedRational} {n₁ d₁ n₂ d₂ : Int}
    (ha : Rep a n₁ d₁) (hb : Rep b n₂ d₂) :
    Rep (a * b) (n₁ * n₂) (d₁ * d₂) := by
  unfold Rep at *
  have hDen : ((a.val.den : Int) * b.val.den) ≠ 0 := Int.mul_ne_zero (den_ne_zero a) (den_ne_zero b)
  apply (Int.mul_eq_mul_right_iff hDen).mp
  calc (a * b).val.num * (d₁ * d₂) * ((a.val.den : Int) * b.val.den)
      = ((a * b).val.num * ((a.val.den : Int) * b.val.den)) * (d₁ * d₂) := by ac_rfl
    _ = ((a.val.num * b.val.num) * (a * b).val.den) * (d₁ * d₂) := by rw [mul_cross_mul]
    _ = (a.val.num * d₁) * (b.val.num * d₂) * (a * b).val.den := by ac_rfl
    _ = (n₁ * a.val.den) * (n₂ * b.val.den) * (a * b).val.den := by rw [ha, hb]
    _ = (n₁ * n₂) * (a * b).val.den * ((a.val.den : Int) * b.val.den) := by ac_rfl

private theorem rep_neg {a : ReducedRational} {n d : Int} (ha : Rep a n d) : Rep (-a) (-n) d := by
  unfold Rep at *
  apply (Int.mul_eq_mul_right_iff (den_ne_zero a)).mp
  calc (-a).val.num * d * a.val.den = ((-a).val.num * a.val.den) * d := by ac_rfl
    _ = ((-a.val.num) * (-a).val.den) * d := by rw [neg_cross_mul]
    _ = (-(a.val.num * d)) * (-a).val.den := by simp only [Int.neg_mul]; ac_rfl
    _ = (-(n * a.val.den)) * (-a).val.den := by rw [ha]
    _ = (-n) * (-a).val.den * a.val.den := by simp only [Int.neg_mul]; ac_rfl

private theorem eq_of_rep {x y : ReducedRational} {n d : Int} (hd : d ≠ 0)
    (hx : Rep x n d) (hy : Rep y n d) : x = y :=
  (eq_iff_cross_mul x y).mpr <| (Int.mul_eq_mul_right_iff hd).mp <| by
    unfold Rep at hx hy
    calc x.val.num * y.val.den * d = (x.val.num * d) * y.val.den := by ac_rfl
      _ = (n * x.val.den) * y.val.den := by rw [hx]
      _ = (n * y.val.den) * x.val.den := by ac_rfl
      _ = (y.val.num * d) * x.val.den := by rw [hy]
      _ = y.val.num * x.val.den * d := by ac_rfl

/-- **Constructive Certified `LawfulField ReducedRational`** (pure `Init`, `0 Classical.choice`). -/
instance instLawfulFieldReducedRational : LawfulField ReducedRational where
  one_ne_zero := fun h => absurd (congrArg (fun x : ReducedRational => x.val.num) h) (by decide)
  add_comm a b :=
    eq_of_rep (Int.mul_ne_zero (den_ne_zero a) (den_ne_zero b))
      (rep_add (rep_self a) (rep_self b))
      (by
        have h := rep_add (rep_self b) (rep_self a)
        rwa [Int.add_comm (b.val.num * a.val.den), Int.mul_comm (b.val.den : Int)] at h)
  add_assoc a b c :=
    eq_of_rep (Int.mul_ne_zero (Int.mul_ne_zero (den_ne_zero a) (den_ne_zero b)) (den_ne_zero c))
      (rep_add (rep_add (rep_self a) (rep_self b)) (rep_self c))
      (by
        have h := rep_add (rep_self a) (rep_add (rep_self b) (rep_self c))
        unfold Rep at h ⊢
        rw [Int.mul_assoc (a.val.den : Int), h]; simp only [Int.add_mul]; ac_rfl)
  add_zero a :=
    eq_of_rep (den_ne_zero a)
      (by
        have h := rep_add (rep_self a) (rep_self 0)
        simpa only [Rep, show (0 : ReducedRational).val.num = 0 from rfl,
          show ((0 : ReducedRational).val.den : Int) = 1 from rfl,
          Int.mul_one, Int.zero_mul, Int.add_zero] using h)
      (rep_self a)
  add_neg_cancel a :=
    eq_of_rep (Int.mul_ne_zero (den_ne_zero a) (den_ne_zero a))
      (by
        have h := rep_add (rep_self a) (rep_neg (rep_self a))
        unfold Rep at h ⊢
        rwa [Int.neg_mul, ← Int.sub_eq_add_neg, Int.sub_self] at h)
      (by unfold Rep; change (0 : Int) * _ = 0 * _; simp)
  mul_comm a b :=
    eq_of_rep (Int.mul_ne_zero (den_ne_zero a) (den_ne_zero b))
      (rep_mul (rep_self a) (rep_self b))
      (by
        have h := rep_mul (rep_self b) (rep_self a)
        rwa [Int.mul_comm b.val.num, Int.mul_comm (b.val.den : Int)] at h)
  mul_assoc a b c :=
    eq_of_rep (Int.mul_ne_zero (Int.mul_ne_zero (den_ne_zero a) (den_ne_zero b)) (den_ne_zero c))
      (rep_mul (rep_mul (rep_self a) (rep_self b)) (rep_self c))
      (by
        have h := rep_mul (rep_self a) (rep_mul (rep_self b) (rep_self c))
        unfold Rep at h ⊢; simpa only [Int.mul_assoc] using h)
  mul_one a :=
    eq_of_rep (den_ne_zero a)
      (by
        have h := rep_mul (rep_self a) (rep_self 1)
        simpa only [Rep, show (1 : ReducedRational).val.num = 1 from rfl,
          show ((1 : ReducedRational).val.den : Int) = 1 from rfl, Int.mul_one] using h)
      (rep_self a)
  left_distrib a b c :=
    eq_of_rep (Int.mul_ne_zero (Int.mul_ne_zero (den_ne_zero a) (den_ne_zero b))
        (Int.mul_ne_zero (den_ne_zero a) (den_ne_zero c)))
      (by
        have h := rep_scale (a.val.den : Int) (rep_mul (rep_self a) (rep_add (rep_self b) (rep_self c)))
        unfold Rep at h ⊢
        have hD : (a.val.den : Int) * (a.val.den * (b.val.den * c.val.den)) =
            (a.val.den * b.val.den) * (a.val.den * c.val.den) := by ac_rfl
        have hN : (a.val.den : Int) * (a.val.num * (b.val.num * c.val.den + c.val.num * b.val.den)) =
            (a.val.num * b.val.num) * (a.val.den * c.val.den) +
            (a.val.num * c.val.num) * (a.val.den * b.val.den) := by
          simp only [Int.mul_add]; ac_rfl
        rwa [hD, hN] at h)
      (rep_add (rep_mul (rep_self a) (rep_self b)) (rep_mul (rep_self a) (rep_self c)))
  mul_inv_cancel a ha := (eq_iff_cross_mul _ _).mpr <| by
    have hD : ((a.val.den : Int) * (ComputableField.inv a).val.den) ≠ 0 :=
      Int.mul_ne_zero (den_ne_zero a) (den_ne_zero (ComputableField.inv a))
    apply (Int.mul_eq_mul_right_iff hD).mp
    change (a * ComputableField.inv a).val.num * (1 : Int) * _ = (1 : Int) * _ * _
    rw [Int.mul_one, Int.one_mul, mul_cross_mul, Int.mul_comm a.val.num, inv_cross_mul a ha]; ac_rfl
  sub_eq_add_neg _ _ := rfl
  div_eq_mul_inv _ _ := rfl

/-- Characteristic-zero witness in ℚ (`1 + 1 ≠ 0`). -/
theorem two_ne_zero_rat : (1 + 1 : ReducedRational) ≠ 0 := fun h =>
  absurd (congrArg (fun x : ReducedRational => x.val.num) h) (by decide)

end Proofs.Algebra.Rational
