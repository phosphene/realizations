module

public import Realizations.Field

@[expose] public section

/-!
# Proofs.Algebra.LawfulField (Layer 3 — Constructive Lawful Field Class)

Pairs the proof-free operational class `Realizations.ComputableField F` (Layer 1c, pure `Type`,
finite or infinite) with its purely constructive algebraic axioms `LawfulField F` (Layer 3,
pure `Prop`, zero `Classical.choice`, zero `Init.Grind`).
-/

namespace Proofs.Algebra

open Realizations

/-- Purely constructive field axioms over any operational `ComputableField F` (finite or infinite). -/
class LawfulField (F : Type) [ComputableField F] : Prop where
  one_ne_zero    : (1 : F) ≠ 0
  add_comm       : ∀ a b : F, a + b = b + a
  add_assoc      : ∀ a b c : F, (a + b) + c = a + (b + c)
  add_zero       : ∀ a : F, a + 0 = a
  add_neg_cancel : ∀ a : F, a + (-a) = 0
  mul_comm       : ∀ a b : F, a * b = b * a
  mul_assoc      : ∀ a b c : F, (a * b) * c = a * (b * c)
  mul_one        : ∀ a : F, a * 1 = a
  left_distrib   : ∀ a b c : F, a * (b + c) = a * b + a * c
  mul_inv_cancel : ∀ a : F, a ≠ 0 → a * ComputableField.inv a = 1
  sub_eq_add_neg : ∀ a b : F, a - b = a + (-b)
  div_eq_mul_inv : ∀ a b : F, a / b = a * ComputableField.inv b

namespace LawfulField

instance {F : Type} [ComputableField F] [LawfulField F] :
    Std.Associative (α := F) (· + ·) := ⟨LawfulField.add_assoc⟩

instance {F : Type} [ComputableField F] [LawfulField F] :
    Std.Commutative (α := F) (· + ·) := ⟨LawfulField.add_comm⟩

instance {F : Type} [ComputableField F] [LawfulField F] :
    Std.Associative (α := F) (· * ·) := ⟨LawfulField.mul_assoc⟩

instance {F : Type} [ComputableField F] [LawfulField F] :
    Std.Commutative (α := F) (· * ·) := ⟨LawfulField.mul_comm⟩

end LawfulField

end Proofs.Algebra
