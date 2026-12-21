module

public import Realizations.FiniteFields.Class

@[expose] public section

/-!
# Proofs.Algebra.LawfulField (Layer 3 — Constructive Lawful Field Class & Reflection Bridge)

Pairs the proof-free operational class `Realizations.ComputableField F` (Layer 1c, pure `Type`)
with its purely constructive algebraic axioms `LawfulField F` (Layer 3, pure `Prop`, zero
`Classical.choice`, zero `Init.Grind`). Provides `LawfulField.ofCheckLaws`, reflecting
`ComputableField.checkLaws F = true` into the full field axioms for any finite field.
-/

namespace Proofs.Algebra

open Realizations

/-- Purely constructive field axioms over an operational `ComputableField F`. -/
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

/-- Constructive reflection bridge: lifts `ComputableField.checkLaws F = true` over an
    exhaustive finite carrier into a certified `LawfulField F` (zero `Classical.choice`). -/
theorem ofCheckLaws {F : Type} [ComputableField F]
    (hAll : ∀ a : F, a ∈ ComputableField.all)
    (hLaws : ComputableField.checkLaws F = true)
    (hSub : ∀ a b : F, a - b = a + (-b))
    (hDiv : ∀ a b : F, a / b = a * ComputableField.inv b) :
    LawfulField F := by
  unfold ComputableField.checkLaws at hLaws
  simp only [Bool.and_eq_true] at hLaws
  rcases hLaws with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h10, hAC⟩, hAA⟩, hAZ⟩, hAN⟩, hMC⟩, hMA⟩, hMO⟩, hLD⟩, hInv⟩
  refine
    { one_ne_zero := bne_iff_ne.mp h10
      add_comm := fun a b =>
        beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hAC a (hAll a)) b (hAll b))
      add_assoc := fun a b c =>
        beq_iff_eq.mp (List.all_eq_true.mp
          (List.all_eq_true.mp (List.all_eq_true.mp hAA a (hAll a)) b (hAll b)) c (hAll c))
      add_zero := fun a =>
        beq_iff_eq.mp (List.all_eq_true.mp hAZ a (hAll a))
      add_neg_cancel := fun a =>
        beq_iff_eq.mp (List.all_eq_true.mp hAN a (hAll a))
      mul_comm := fun a b =>
        beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hMC a (hAll a)) b (hAll b))
      mul_assoc := fun a b c =>
        beq_iff_eq.mp (List.all_eq_true.mp
          (List.all_eq_true.mp (List.all_eq_true.mp hMA a (hAll a)) b (hAll b)) c (hAll c))
      mul_one := fun a =>
        beq_iff_eq.mp (List.all_eq_true.mp hMO a (hAll a))
      left_distrib := fun a b c =>
        beq_iff_eq.mp (List.all_eq_true.mp
          (List.all_eq_true.mp (List.all_eq_true.mp hLD a (hAll a)) b (hAll b)) c (hAll c))
      mul_inv_cancel := fun a ha => by
        have h := List.all_eq_true.mp hInv a (hAll a)
        rw [beq_false_of_ne ha] at h
        exact beq_iff_eq.mp h
      sub_eq_add_neg := hSub
      div_eq_mul_inv := hDiv }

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
