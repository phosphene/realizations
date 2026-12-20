import Realizations.FiniteFields.F3

/-!
# Proofs.F3Field (Layer 3 — Finite Field Ring Lemmas for 𝔽₃)

Pure-`Init` algebraic lemmas on `Realizations.F3`, each proved constructively by
finite case exhaustion (`decide`), providing a lightweight zero-dependency algebra base
for `Proofs.F3Det3` and `Proofs.F3Fano`.
-/

namespace Proofs.F3Field

open Realizations

theorem f3_add_comm (a b : F3) : a + b = b + a := by cases a <;> cases b <;> rfl
theorem f3_add_assoc (a b c : F3) : (a + b) + c = a + (b + c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem f3_add_zero (a : F3) : a + 0 = a := by cases a <;> rfl
theorem f3_zero_add (a : F3) : 0 + a = a := by cases a <;> rfl
theorem f3_add_neg (a : F3) : a + (-a) = 0 := by cases a <;> rfl
theorem f3_sub_eq_add_neg (a b : F3) : a - b = a + (-b) := by cases a <;> cases b <;> rfl
theorem f3_sub_self (a : F3) : a - a = 0 := by cases a <;> rfl
theorem f3_neg_neg (a : F3) : -(-a) = a := by cases a <;> rfl
theorem f3_neg_zero : -(0 : F3) = 0 := rfl
theorem f3_neg_add (a b : F3) : -(a + b) = -a + -b := by cases a <;> cases b <;> rfl
theorem f3_neg_sub (a b : F3) : -(a - b) = b - a := by cases a <;> cases b <;> rfl

theorem f3_mul_comm (a b : F3) : a * b = b * a := by cases a <;> cases b <;> rfl
theorem f3_mul_assoc (a b c : F3) : (a * b) * c = a * (b * c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem f3_mul_zero (a : F3) : a * 0 = 0 := by cases a <;> rfl
theorem f3_zero_mul (a : F3) : 0 * a = 0 := by cases a <;> rfl
theorem f3_mul_one (a : F3) : a * 1 = a := by cases a <;> rfl
theorem f3_one_mul (a : F3) : 1 * a = a := by cases a <;> rfl
theorem f3_left_distrib (a b c : F3) : a * (b + c) = a * b + a * c := by
  cases a <;> cases b <;> cases c <;> rfl
theorem f3_right_distrib (a b c : F3) : (a + b) * c = a * c + b * c := by
  cases a <;> cases b <;> cases c <;> rfl
theorem f3_mul_sub (a b c : F3) : a * (b - c) = a * b - a * c := by
  cases a <;> cases b <;> cases c <;> rfl
theorem f3_sub_mul (a b c : F3) : (a - b) * c = a * c - b * c := by
  cases a <;> cases b <;> cases c <;> rfl
theorem f3_mul_neg (a b : F3) : a * (-b) = -(a * b) := by cases a <;> cases b <;> rfl
theorem f3_neg_mul (a b : F3) : (-a) * b = -(a * b) := by cases a <;> cases b <;> rfl

theorem f3_mul_eq_zero {a b : F3} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases a <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h

theorem f3_mul_ne_zero {a b : F3} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  fun h => (f3_mul_eq_zero h).elim ha hb

theorem f3_add_sub_swap (a b c d : F3) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [f3_add_assoc, ← f3_add_assoc b c d, f3_add_comm b c, f3_add_assoc c b d, ← f3_add_assoc]

theorem f3_add_sub_eq (a b c d : F3) : (a - b) + (c - d) = (a + c) - (b + d) := by
  rw [f3_sub_eq_add_neg, f3_sub_eq_add_neg, f3_sub_eq_add_neg, f3_neg_add, f3_add_sub_swap]

theorem f3_solve_add_zero {a b c : F3} (h : a + b + c = 0) : a = -(b + c) := by
  cases a <;> cases b <;> cases c <;> first | rfl | cases h

theorem f3_mul_inv_self {a : F3} (ha : a ≠ 0) : a * F3.inv a = 1 := by
  cases a with
  | zero => exact absurd rfl ha
  | one  => rfl
  | two  => rfl

theorem f3_neg_self_add (a : F3) : (-a) + (-a) = a := by cases a <;> rfl

instance : Std.Associative (α := F3) (· + ·) := ⟨f3_add_assoc⟩
instance : Std.Commutative (α := F3) (· + ·) := ⟨f3_add_comm⟩
instance : Std.Associative (α := F3) (· * ·) := ⟨f3_mul_assoc⟩
instance : Std.Commutative (α := F3) (· * ·) := ⟨f3_mul_comm⟩

end Proofs.F3Field
