module

@[expose] public section

/-!
# Realizations.FiniteFields.Class

Pure-`Init` computational finite-field interface and generic exhaustive law checker.
Designed to Phosphene Lean 4 DFT Standards:
- Strictly pure `Init` (zero Mathlib, zero Batteries)
- Bundled operational superclasses (`extends`) eliminating downstream typeclass boilerplate
- Single polymorphic `ComputableField.checkLaws` oracle shared across all finite fields
-/

namespace Realizations

/-- Minimal bundled interface for finite computational fields used in coordinate realizations. -/
class ComputableField (F : Type) extends
    Inhabited F,
    Zero F, One F, Add F, Mul F, Neg F, Sub F, Div F where
  /-- Decidable equality on the finite field carrier. -/
  decEq : DecidableEq F
  /-- Total multiplicative inverse (convention: `inv 0 = 0`). -/
  inv : F → F
  /-- Finite list of all carrier elements for exhaustive reflection / PBT. -/
  all : List F
  /-- Zero test predicate. -/
  isZero : F → Bool := fun x => @decide (x = 0) (decEq x 0)
  /-- Characteristic of the field (e.g. 2 for 𝔽₂, 3 for 𝔽₃). -/
  char : Nat

instance (priority := low) {F : Type} [h : ComputableField F] : DecidableEq F :=
  h.decEq

namespace ComputableField

/-- Polymorphic executable field-law checker over any finite `ComputableField`. -/
def checkLaws (F : Type) [ComputableField F] : Bool :=
  let elts := ComputableField.all (F := F)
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

end ComputableField

end Realizations
