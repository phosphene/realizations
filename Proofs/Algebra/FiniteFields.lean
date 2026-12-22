module

public import Realizations.FiniteFields.F2
public import Realizations.FiniteFields.F3
public import Realizations.FiniteFields.F5
public import Proofs.Algebra.LawfulField

public section

/-!
# Proofs.Algebra.FiniteFields (Layer 3 — Reflection Bridge & Certified Finite `LawfulField` Instances)

Provides `ofCheckLaws` lifting `FiniteComputableField.checkLaws F = true` constructively
(zero `Classical.choice`) into `LawfulField F`, and discharges certified instances for
`F2`, `F3`, and `F5`.
-/

namespace Proofs.Algebra.FiniteFields

open Realizations
open Proofs.Algebra

/-- Constructive reflection bridge: lifts `FiniteComputableField.checkLaws F = true` over an
    exhaustive finite carrier into a certified `LawfulField F` (zero `Classical.choice`). -/
theorem ofCheckLaws {F : Type} [FiniteComputableField F]
    (hAll : ∀ a : F, a ∈ FiniteComputableField.all)
    (hLaws : FiniteComputableField.checkLaws F = true)
    (hSub : ∀ a b : F, a - b = a + (-b))
    (hDiv : ∀ a b : F, a / b = a * ComputableField.inv b) :
    LawfulField F := by
  unfold FiniteComputableField.checkLaws at hLaws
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

theorem mem_all_f2 (a : F2) : a ∈ FiniteComputableField.all := by
  cases a <;> decide

theorem mem_all_f3 (a : F3) : a ∈ FiniteComputableField.all := by
  cases a <;> decide

theorem mem_all_f5 (a : F5) : a ∈ FiniteComputableField.all := by
  cases a <;> decide

instance instLawfulFieldF2 : LawfulField F2 :=
  ofCheckLaws mem_all_f2 (by decide) (fun _ _ => rfl) (fun _ _ => rfl)

instance instLawfulFieldF3 : LawfulField F3 :=
  ofCheckLaws mem_all_f3 (by decide) (fun _ _ => rfl) (fun _ _ => rfl)

instance instLawfulFieldF5 : LawfulField F5 :=
  ofCheckLaws mem_all_f5 (by decide) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Characteristic-2 witness in 𝔽₂ (`1 + 1 = 0`). -/
theorem two_eq_zero_f2 : (1 + 1 : F2) = 0 := rfl

/-- Odd-characteristic witness in 𝔽₃ (`1 + 1 ≠ 0`). -/
theorem two_ne_zero_f3 : (1 + 1 : F3) ≠ 0 := by decide

/-- Odd-characteristic witness in 𝔽₅ (`1 + 1 ≠ 0`). -/
theorem two_ne_zero_f5 : (1 + 1 : F5) ≠ 0 := by decide

end Proofs.Algebra.FiniteFields
