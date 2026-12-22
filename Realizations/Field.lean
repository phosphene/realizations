module

@[expose] public section

/-!
# Realizations.Field

Pure-`Init` computational field interface supporting both finite Galois fields (`F2`, `F3`, `F5`)
and infinite exact fields (`Rational`). Keeps finiteness (`all`, `char`, `checkLaws`) cleanly
separated in `Realizations.FiniteFields.Class` (`FiniteComputableField`).
-/

namespace Realizations

/-- Minimal bundled interface for computational fields (finite or infinite) used in
    coordinate realizations. -/
class ComputableField (F : Type) extends
    Inhabited F,
    Zero F, One F, Add F, Mul F, Neg F, Sub F, Div F where
  /-- Decidable equality on the field carrier. -/
  decEq : DecidableEq F
  /-- Total multiplicative inverse (convention: `inv 0 = 0`). -/
  inv : F → F
  /-- Zero test predicate. -/
  isZero : F → Bool := fun x => @decide (x = 0) (decEq x 0)

instance (priority := low) {F : Type} [h : ComputableField F] : DecidableEq F :=
  h.decEq

end Realizations
