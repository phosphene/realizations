module

public import Realizations.FiniteFields.Class
meta import Realizations.Field
meta import Realizations.FiniteFields.Class

@[expose] public section

/-!
# Realizations.FiniteFields.F5

Layer 1 computable Galois field 𝔽₅ (ℤ / 5ℤ) in pure Lean 4 `Init`.
Encoded as a 5-constructor inductive enum (zero `Nat.mod` / `Fin` proof terms) for
O(1) kernel reduction across independent proof checkers, yielding ℙ²(𝔽₅) (31 points/lines).
-/

namespace Realizations

/-- The five-element Galois field 𝔽₅ (ℤ / 5ℤ) as a pure inductive enum. -/
inductive F5 : Type
  | zero  : F5
  | one   : F5
  | two   : F5
  | three : F5
  | four  : F5
  deriving DecidableEq, Repr, Inhabited

namespace F5

/-- Construct an element of 𝔽₅ from a natural number modulo 5. -/
def fromNat (n : Nat) : F5 :=
  match n % 5 with
  | 0 => .zero
  | 1 => .one
  | 2 => .two
  | 3 => .three
  | _ => .four

instance : OfNat F5 0 := ⟨.zero⟩
instance : OfNat F5 1 := ⟨.one⟩
instance : OfNat F5 2 := ⟨.two⟩
instance : OfNat F5 3 := ⟨.three⟩
instance : OfNat F5 4 := ⟨.four⟩
instance (n : Nat) : OfNat F5 n := ⟨F5.fromNat n⟩
instance : Zero F5 := ⟨.zero⟩
instance : One F5  := ⟨.one⟩

/-- Cyclic successor `a + 1` in 𝔽₅. -/
def succ : F5 → F5
  | .zero => .one | .one => .two | .two => .three | .three => .four | .four => .zero

/-- Cyclic predecessor `a - 1` in 𝔽₅. -/
def pred : F5 → F5
  | .zero => .four | .one => .zero | .two => .one | .three => .two | .four => .three

/-- Addition in 𝔽₅ (at most 2 constructor steps, zero `Nat` reduction). -/
def add : F5 → F5 → F5
  | .zero,  b => b
  | .one,   b => succ b
  | .two,   b => succ (succ b)
  | .three, b => pred (pred b)
  | .four,  b => pred b

/-- Additive negation in 𝔽₅ (`-1 = 4`, `-2 = 3`). -/
def neg : F5 → F5
  | .zero => .zero | .one => .four | .two => .three | .three => .two | .four => .one

/-- Multiplication in 𝔽₅ (pure constructor arithmetic, zero `Nat.mod`). -/
def mul : F5 → F5 → F5
  | .zero,  _ => .zero
  | .one,   b => b
  | .two,   b => add b b
  | .three, b => neg (add b b)
  | .four,  b => neg b

/-- Multiplicative inverse in 𝔽₅ (`0⁻¹ = 0`, `1⁻¹ = 1`, `2⁻¹ = 3`, `3⁻¹ = 2`, `4⁻¹ = 4`). -/
def inv : F5 → F5
  | .zero => .zero | .one => .one | .two => .three | .three => .two | .four => .four

instance : Add F5 := ⟨F5.add⟩
instance : Mul F5 := ⟨F5.mul⟩
instance : Neg F5 := ⟨F5.neg⟩
instance : Sub F5 := ⟨fun a b => F5.add a (F5.neg b)⟩
instance : Div F5 := ⟨fun a b => F5.mul a (F5.inv b)⟩

/-- Full finite universe of 𝔽₅. -/
def all : List F5 := [.zero, .one, .two, .three, .four]

instance : FiniteComputableField F5 where
  decEq := inferInstance
  inv   := F5.inv
  all   := F5.all
  char  := 5

/-- Executable field law checker for 𝔽₅ (delegated to polymorphic reflection oracle). -/
def checkLaws : Bool := FiniteComputableField.checkLaws F5

#guard F5.checkLaws = true
#guard (2 * 3 : F5) = 1
#guard (4 * 4 : F5) = 1
#guard (2 + 3 : F5) = 0
#guard (-(2 : F5)) = 3

end F5

end Realizations
