module

public import Realizations.FiniteFields.Class
meta import Realizations.Field
meta import Realizations.FiniteFields.Class

@[expose] public section

/-!
# Realizations.FiniteFields.F2

Layer 1 computable Galois field 𝔽₂ (ℤ / 2ℤ) in pure Lean 4 `Init`.
-/

namespace Realizations

/-- The two-element Galois field 𝔽₂. -/
inductive F2 where
  | zero : F2
  | one  : F2
  deriving DecidableEq, Repr, Inhabited

namespace F2

instance : Zero F2 := ⟨F2.zero⟩
instance : One F2  := ⟨F2.one⟩
instance : OfNat F2 0 := ⟨F2.zero⟩
instance : OfNat F2 1 := ⟨F2.one⟩

/-- Addition in 𝔽₂ (Boolean XOR / characteristic 2). -/
def add : F2 → F2 → F2
  | zero, x    => x
  | x,    zero => x
  | one,  one  => zero

/-- Multiplication in 𝔽₂ (Boolean AND). -/
def mul : F2 → F2 → F2
  | one, one => one
  | _,   _   => zero

/-- Additive negation in 𝔽₂ (identity, since `-x = x` in characteristic 2). -/
def neg (x : F2) : F2 := x

/-- Multiplicative inverse in 𝔽₂ (`1⁻¹ = 1`, `0⁻¹ = 0` by convention). -/
def inv : F2 → F2
  | one  => one
  | zero => zero

instance : Add F2 := ⟨F2.add⟩
instance : Mul F2 := ⟨F2.mul⟩
instance : Neg F2 := ⟨F2.neg⟩
instance : Sub F2 := ⟨fun a b => F2.add a (F2.neg b)⟩
instance : Div F2 := ⟨fun a b => F2.mul a (F2.inv b)⟩

/-- Full finite universe of 𝔽₂. -/
def all : List F2 := [zero, one]

instance : FiniteComputableField F2 where
  decEq := inferInstance
  inv   := F2.inv
  all   := F2.all
  char  := 2

/-- Executable field law checker for 𝔽₂ (delegated to polymorphic reflection oracle). -/
def checkLaws : Bool := FiniteComputableField.checkLaws F2

#guard F2.checkLaws = true
#guard (1 + 1 : F2) = 0
#guard (1 * 1 : F2) = 1
#guard (1 + 0 : F2) = 1

end F2

end Realizations
