module

public import Realizations.FiniteFields.Class
meta import Realizations.Field
meta import Realizations.FiniteFields.Class

@[expose] public section

/-!
# Realizations.FiniteFields.F3

Layer 1 computable Galois field 𝔽₃ (ℤ / 3ℤ) in pure Lean 4 `Init`.
-/

namespace Realizations

/-- The three-element Galois field 𝔽₃. -/
inductive F3 where
  | zero : F3
  | one  : F3
  | two  : F3
  deriving DecidableEq, Repr, Inhabited

namespace F3

instance : Zero F3 := ⟨F3.zero⟩
instance : One F3  := ⟨F3.one⟩
instance : OfNat F3 0 := ⟨F3.zero⟩
instance : OfNat F3 1 := ⟨F3.one⟩
instance : OfNat F3 2 := ⟨F3.two⟩

/-- Addition modulo 3. -/
def add : F3 → F3 → F3
  | zero, x    => x
  | x,    zero => x
  | one,  one  => two
  | one,  two  => zero
  | two,  one  => zero
  | two,  two  => one

/-- Multiplication modulo 3. -/
def mul : F3 → F3 → F3
  | zero, _    => zero
  | _,    zero => zero
  | one,  x    => x
  | x,    one  => x
  | two,  two  => one

/-- Negation modulo 3. -/
def neg : F3 → F3
  | zero => zero
  | one  => two
  | two  => one

/-- Inversion modulo 3 (`1⁻¹ = 1`, `2⁻¹ = 2` since `2 * 2 = 1`, `0⁻¹ = 0`). -/
def inv : F3 → F3
  | zero => zero
  | one  => one
  | two  => two

instance : Add F3 := ⟨F3.add⟩
instance : Mul F3 := ⟨F3.mul⟩
instance : Neg F3 := ⟨F3.neg⟩
instance : Sub F3 := ⟨fun a b => F3.add a (F3.neg b)⟩
instance : Div F3 := ⟨fun a b => F3.mul a (F3.inv b)⟩

/-- Full finite universe of 𝔽₃. -/
def all : List F3 := [zero, one, two]

instance : FiniteComputableField F3 where
  decEq := inferInstance
  inv   := F3.inv
  all   := F3.all
  char  := 3

/-- Executable field law checker for 𝔽₃ (delegated to polymorphic reflection oracle). -/
def checkLaws : Bool := FiniteComputableField.checkLaws F3

#guard F3.checkLaws = true
#guard (1 + 1 : F3) = 2
#guard (1 + 2 : F3) = 0
#guard (2 * 2 : F3) = 1
#guard (-(1 : F3)) = 2

end F3

end Realizations
