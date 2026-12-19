import Realizations.FiniteFields.Class

/-!
# Realizations.FiniteFields.F5

Layer 1 computable Galois field 𝔽₅ (ℤ / 5ℤ) in pure Lean 4 `Init`.
Provides a 31-point, 31-line finite projective plane P²(𝔽₅) for nontrivial
computational reflection and `Plausible` randomized cross-checking.
-/

namespace Realizations

/-- The five-element Galois field 𝔽₅ (ℤ / 5ℤ). -/
structure F5 where
  val : Fin 5
  deriving DecidableEq, Repr, Inhabited

namespace F5

/-- Construct an element of 𝔽₅ from a natural number modulo 5. -/
def ofNat (n : Nat) : F5 :=
  ⟨⟨n % 5, Nat.mod_lt n (by decide)⟩⟩

instance (n : Nat) : OfNat F5 n := ⟨F5.ofNat n⟩
instance : Zero F5 := ⟨F5.ofNat 0⟩
instance : One F5  := ⟨F5.ofNat 1⟩

/-- Addition modulo 5. -/
def add (a b : F5) : F5 :=
  F5.ofNat (a.val.val + b.val.val)

/-- Multiplication modulo 5. -/
def mul (a b : F5) : F5 :=
  F5.ofNat (a.val.val * b.val.val)

/-- Additive negation modulo 5. -/
def neg (a : F5) : F5 :=
  F5.ofNat (5 - a.val.val)

/-- Multiplicative inverse modulo 5 (`0⁻¹ = 0`, `1⁻¹ = 1`, `2⁻¹ = 3`, `3⁻¹ = 2`, `4⁻¹ = 4`). -/
def inv (a : F5) : F5 :=
  match a.val.val with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | _ => 4

instance : Add F5 := ⟨F5.add⟩
instance : Mul F5 := ⟨F5.mul⟩
instance : Neg F5 := ⟨F5.neg⟩
instance : Sub F5 := ⟨fun a b => F5.add a (F5.neg b)⟩
instance : Div F5 := ⟨fun a b => F5.mul a (F5.inv b)⟩

/-- Full finite universe of 𝔽₅. -/
def all : List F5 := [0, 1, 2, 3, 4]

instance : ComputableField F5 where
  inv  := F5.inv
  all  := F5.all
  char := 5

/-- Executable field law checker for 𝔽₅ (delegated to polymorphic reflection oracle). -/
def checkLaws : Bool := ComputableField.checkLaws F5

#guard F5.checkLaws = true
#guard (2 * 3 : F5) = 1
#guard (4 * 4 : F5) = 1
#guard (2 + 3 : F5) = 0
#guard (-(2 : F5)) = 3

end F5

end Realizations
