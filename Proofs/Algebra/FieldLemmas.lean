module

public import Proofs.Algebra.LawfulField

public section

/-!
# Proofs.Algebra.FieldLemmas (Layer 3 — Constructive Derived Field Lemmas & `@[simp]` Set)

Purely constructive (`0 Classical.choice`, `DecidableEq`-driven) equational and integral-domain
lemmas over any `[LawfulField F]`, verified against Batteries `simpNF` / `simpComm` linters.
-/

namespace Proofs.Algebra.LawfulField

open Realizations

variable {F : Type} [ComputableField F] [LawfulField F]

attribute [simp] LawfulField.add_zero LawfulField.add_neg_cancel LawfulField.mul_one

@[simp] theorem zero_add (a : F) : 0 + a = a := by
  rw [LawfulField.add_comm, LawfulField.add_zero]
@[simp] theorem neg_add_cancel (a : F) : (-a) + a = 0 := by
  rw [LawfulField.add_comm, LawfulField.add_neg_cancel]
@[simp] theorem one_mul (a : F) : 1 * a = a := by
  rw [LawfulField.mul_comm, LawfulField.mul_one]

theorem add_left_cancel {a b c : F} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun x => (-a) + x) h
  simpa only [← LawfulField.add_assoc, neg_add_cancel, zero_add] using h1

theorem add_right_cancel {a b c : F} (h : a + c = b + c) : a = b :=
  add_left_cancel (by rwa [LawfulField.add_comm c a, LawfulField.add_comm c b])

theorem eq_neg_of_add_eq_zero {a b : F} (h : a + b = 0) : a = -b :=
  add_right_cancel (c := b) (by rw [h, neg_add_cancel])

@[simp] theorem neg_zero : -(0 : F) = 0 :=
  (eq_neg_of_add_eq_zero (LawfulField.add_zero 0)).symm

@[simp] theorem neg_neg (a : F) : -(-a) = a :=
  (eq_neg_of_add_eq_zero (LawfulField.add_neg_cancel a)).symm

@[simp] theorem neg_add (a b : F) : -(a + b) = (-a) + (-b) :=
  Eq.symm <| eq_neg_of_add_eq_zero (a := (-a) + (-b)) (b := a + b) <| by
    have h : ((-a) + (-b)) + (a + b) = ((-a) + a) + ((-b) + b) := by ac_rfl
    rw [h, neg_add_cancel, neg_add_cancel, LawfulField.add_zero]

@[simp] theorem sub_self (a : F) : a - a = 0 := by
  rw [LawfulField.sub_eq_add_neg, LawfulField.add_neg_cancel]
@[simp] theorem sub_zero (a : F) : a - 0 = a := by
  rw [LawfulField.sub_eq_add_neg, neg_zero, LawfulField.add_zero]
@[simp] theorem zero_sub (a : F) : 0 - a = -a := by
  rw [LawfulField.sub_eq_add_neg, zero_add]

theorem eq_of_sub_eq_zero {a b : F} (h : a - b = 0) : a = b := by
  rw [LawfulField.sub_eq_add_neg] at h
  have h1 := eq_neg_of_add_eq_zero h
  rwa [neg_neg] at h1

theorem right_distrib (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [LawfulField.mul_comm, LawfulField.left_distrib, LawfulField.mul_comm c a, LawfulField.mul_comm c b]

@[simp] theorem mul_zero (a : F) : a * 0 = 0 := by
  apply add_left_cancel (a := a * 0)
  rw [← LawfulField.left_distrib, LawfulField.add_zero, LawfulField.add_zero]
@[simp] theorem zero_mul (a : F) : 0 * a = 0 := by rw [LawfulField.mul_comm, mul_zero]

@[simp] theorem mul_neg (a b : F) : a * (-b) = -(a * b) :=
  eq_neg_of_add_eq_zero (by rw [← LawfulField.left_distrib, neg_add_cancel, mul_zero])
@[simp] theorem neg_mul (a b : F) : (-a) * b = -(a * b) := by
  rw [LawfulField.mul_comm, mul_neg, LawfulField.mul_comm]

theorem mul_sub (a b c : F) : a * (b - c) = a * b - a * c := by
  rw [LawfulField.sub_eq_add_neg, LawfulField.sub_eq_add_neg, LawfulField.left_distrib, mul_neg]
theorem sub_mul (a b c : F) : (a - b) * c = a * c - b * c := by
  rw [LawfulField.sub_eq_add_neg, LawfulField.sub_eq_add_neg, right_distrib, neg_mul]
theorem neg_sub (a b : F) : -(a - b) = b - a := by
  rw [LawfulField.sub_eq_add_neg, LawfulField.sub_eq_add_neg, neg_add, neg_neg, LawfulField.add_comm]

theorem inv_mul_cancel {a : F} (ha : a ≠ 0) : ComputableField.inv a * a = 1 := by
  rw [LawfulField.mul_comm, LawfulField.mul_inv_cancel a ha]

theorem mul_eq_zero {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  if ha : a = 0 then exact Or.inl ha
  else
    refine Or.inr ?_
    have h1 := congrArg (fun x => ComputableField.inv a * x) h
    rw [← LawfulField.mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
    exact h1

theorem mul_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  fun h => (mul_eq_zero h).elim ha hb
theorem neg_ne_zero {a : F} (ha : a ≠ 0) : -a ≠ 0 := fun h =>
  ha (by rw [← neg_neg a, h, neg_zero])
theorem inv_ne_zero {a : F} (ha : a ≠ 0) : ComputableField.inv a ≠ 0 := fun h =>
  LawfulField.one_ne_zero (F := F) (by rw [← LawfulField.mul_inv_cancel a ha, h, mul_zero])

end Proofs.Algebra.LawfulField
