import Realizations

/-!
# UnitTests.Unit.Fields (Tier 2 — Fine-Grained Finite-Field Unit & Exhaustive Oracles)

Exercises every primitive operation and edge case of `F2`, `F3`, and `F5`:
- Field laws (`ComputableField.checkLaws`)
- Total zero conventions (`0⁻¹ = 0`, `a / 0 = 0`, `isZero`)
- Subtraction/division identities (`a - a = 0`, `a / a = 1` for `a ≠ 0`)
- Cardinality, duplicate-freedom, and characteristic identities
-/

namespace UnitTests.Unit.Fields

open Realizations

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"[UNIT FAIL] {label}"

private def checkFieldEdgeCases (F : Type) [FiniteComputableField F] : Bool :=
  let elts := FiniteComputableField.all (F := F)
  let z : F := 0
  let o : F := 1
  FiniteComputableField.checkLaws F &&
  (elts.length == FiniteComputableField.char (F := F)) &&
  (elts.eraseDups.length == elts.length) &&
  (ComputableField.inv z == z) &&
  (ComputableField.isZero z == true) &&
  (ComputableField.isZero o == false) &&
  elts.all (fun a => (a / z == z) && (a - a == z)) &&
  elts.all (fun a => if a == z then true else (a / a == o) && (ComputableField.isZero a == false))

-- Compile-time Tier 2 `#guard` unit oracles
#guard checkFieldEdgeCases F2 = true
#guard checkFieldEdgeCases F3 = true
#guard checkFieldEdgeCases F5 = true
#guard (1 + 1 : F2) = 0
#guard (1 + 1 + 1 : F3) = 0
#guard (1 + 1 + 1 + 1 + 1 : F5) = 0

/-- Runtime Tier 2 unit suite for finite fields `F2`, `F3`, `F5`. -/
def runFieldUnitTests : IO Unit := do
  assertTrue "F2 field laws & edge cases" (checkFieldEdgeCases F2)
  assertTrue "F3 field laws & edge cases" (checkFieldEdgeCases F3)
  assertTrue "F5 field laws & edge cases" (checkFieldEdgeCases F5)
  IO.println "  ✔ Tier 2 Unit (FiniteFields): F2, F3, F5 laws, zero/inv/div/sub & char checks passed"

end UnitTests.Unit.Fields
