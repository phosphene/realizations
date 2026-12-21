module

public import Realizations.FiniteFields.F2
public import Realizations.FiniteFields.F3
public import Realizations.FiniteFields.F5
public import Proofs.Algebra.LawfulField

public section

/-!
# Proofs.Algebra.FiniteFields (Layer 3 — Certified Constructive `LawfulField` Instances)

Discharges `LawfulField F2`, `LawfulField F3`, and `LawfulField F5` constructively
(zero `Classical.choice`) via `LawfulField.ofCheckLaws`, certifying that the executable
`ComputableField.checkLaws` oracle genuinely establishes the algebraic field axioms.
-/

namespace Proofs.Algebra.FiniteFields

open Realizations
open Proofs.Algebra

theorem mem_all_f2 (a : F2) : a ∈ ComputableField.all := by
  cases a <;> decide

theorem mem_all_f3 (a : F3) : a ∈ ComputableField.all := by
  cases a <;> decide

theorem mem_all_f5 (a : F5) : a ∈ ComputableField.all := by
  cases a <;> decide

instance instLawfulFieldF2 : LawfulField F2 :=
  LawfulField.ofCheckLaws mem_all_f2 (by decide) (fun _ _ => rfl) (fun _ _ => rfl)

instance instLawfulFieldF3 : LawfulField F3 :=
  LawfulField.ofCheckLaws mem_all_f3 (by decide) (fun _ _ => rfl) (fun _ _ => rfl)

instance instLawfulFieldF5 : LawfulField F5 :=
  LawfulField.ofCheckLaws mem_all_f5 (by decide) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Characteristic-2 witness in 𝔽₂ (`1 + 1 = 0`). -/
theorem two_eq_zero_f2 : (1 + 1 : F2) = 0 := rfl

/-- Odd-characteristic witness in 𝔽₃ (`1 + 1 ≠ 0`). -/
theorem two_ne_zero_f3 : (1 + 1 : F3) ≠ 0 := by decide

/-- Odd-characteristic witness in 𝔽₅ (`1 + 1 ≠ 0`). -/
theorem two_ne_zero_f5 : (1 + 1 : F5) ≠ 0 := by decide

end Proofs.Algebra.FiniteFields
