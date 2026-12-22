module

public import Realizations.Field

@[expose] public section

/-!
# Realizations.FiniteFields.Class

Pure-`Init` computational finite-field extension (`FiniteComputableField extends ComputableField`)
and polymorphic exhaustive law checker `FiniteComputableField.checkLaws`.
-/

namespace Realizations

/-- Bundled interface for *finite* computational fields with exhaustive enumeration `all`. -/
class FiniteComputableField (F : Type) extends ComputableField F where
  /-- Finite list of all carrier elements for exhaustive reflection / PBT. -/
  all : List F
  /-- Characteristic (cardinality for prime fields, e.g. 2 for 𝔽₂, 3 for 𝔽₃, 5 for 𝔽₅). -/
  char : Nat

namespace FiniteComputableField

/-- Polymorphic executable field-law checker over any `FiniteComputableField`. -/
def checkLaws (F : Type) [FiniteComputableField F] : Bool :=
  let elts := FiniteComputableField.all (F := F)
  let zero : F := 0
  let one : F := 1
  (one != zero) &&
  elts.all (fun a => elts.all (fun b => a + b == b + a)) &&
  elts.all (fun a => elts.all (fun b => elts.all (fun c => (a + b) + c == a + (b + c)))) &&
  elts.all (fun a => a + zero == a) &&
  elts.all (fun a => a + (-a) == zero) &&
  elts.all (fun a => elts.all (fun b => a * b == b * a)) &&
  elts.all (fun a => elts.all (fun b => elts.all (fun c => (a * b) * c == a * (b * c)))) &&
  elts.all (fun a => a * one == a) &&
  elts.all (fun a => elts.all (fun b => elts.all (fun c => a * (b + c) == (a * b) + (a * c)))) &&
  elts.all (fun a => if a == zero then true else a * ComputableField.inv a == one)

end FiniteComputableField

end Realizations
