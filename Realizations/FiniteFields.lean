import Batteries

/-!
# Realizations.FiniteFields

Layer 1 computable finite-field arithmetic over 𝔽₂ and 𝔽₃.
Designed strictly to Phosphene Lean 4 Engineering & DFT Standards:
- Zero Mathlib footprint (Init + Batteries only)
- Derived `DecidableEq`, `Repr`, `Inhabited`
- Explicit, total algebraic operations
- Enumerable finite carrier lists for computational reflection
-/

namespace Realizations

/-- Minimal interface for finite computational fields used in coordinate realizations. -/
class ComputableField (F : Type) [DecidableEq F] [Inhabited F] [Repr F]
    [Zero F] [One F] [Add F] [Mul F] [Neg F] [Sub F] [Inv F] [Div F] where
  /-- Finite list of all carrier elements for exhaustive reflection / PBT. -/
  all : List F
  /-- Zero test predicate -/
  isZero : F → Bool := fun x => decide (x = 0)
  /-- Characteristic of the field (e.g. 2 for 𝔽₂, 3 for 𝔽₃) -/
  char : Nat

/-! ## The Field 𝔽₂ (Z / 2Z) -/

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

/-- Additive negation in 𝔽₂ (identity, since -x = x in char 2). -/
def neg (x : F2) : F2 := x

/-- Multiplicative inverse in 𝔽₂ (1⁻¹ = 1, 0⁻¹ = 0 by convention). -/
def inv : F2 → F2
  | one => one
  | zero => zero

instance : Add F2 := ⟨F2.add⟩
instance : Mul F2 := ⟨F2.mul⟩
instance : Neg F2 := ⟨F2.neg⟩
instance : Sub F2 := ⟨fun a b => F2.add a (F2.neg b)⟩
instance : Inv F2 := ⟨F2.inv⟩
instance : Div F2 := ⟨fun a b => F2.mul a (F2.inv b)⟩

/-- Full finite universe of 𝔽₂. -/
def all : List F2 := [zero, one]

instance : ComputableField F2 where
  all := F2.all
  char := 2

/-- Executable field law checker for 𝔽₂ (computational reflection). -/
def checkLaws : Bool :=
  let elts := F2.all
  -- Check: a + b = b + a
  elts.all (fun a => elts.all (fun b => (a + b == b + a))) &&
  -- Check: (a + b) + c = a + (b + c)
  elts.all (fun a => elts.all (fun b => elts.all (fun c => ((a + b) + c == a + (b + c))))) &&
  -- Check: a + 0 = a
  elts.all (fun a => (a + 0 == a)) &&
  -- Check: a + (-a) = 0
  elts.all (fun a => (a + (-a) == 0)) &&
  -- Check: a * b = b * a
  elts.all (fun a => elts.all (fun b => (a * b == b * a))) &&
  -- Check: (a * b) * c = a * (b * c)
  elts.all (fun a => elts.all (fun b => elts.all (fun c => ((a * b) * c == a * (b * c))))) &&
  -- Check: a * 1 = a
  elts.all (fun a => (a * 1 == a)) &&
  -- Check: a * (b + c) = (a * b) + (a * c)
  elts.all (fun a => elts.all (fun b => elts.all (fun c => (a * (b + c) == (a * b) + (a * c))))) &&
  -- Check: for all a ≠ 0, a * a⁻¹ = 1
  elts.all (fun a => if a == 0 then true else (a * a⁻¹ == 1))

-- DFT sanity check at compile-time via kernel reflection
#guard F2.checkLaws = true
#guard (1 + 1 : F2) = 0
#guard (1 * 1 : F2) = 1
#guard (1 + 0 : F2) = 1

end F2

/-! ## The Field 𝔽₃ (Z / 3Z) -/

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
  | two,  two  => one  -- (-1) * (-1) = 1

/-- Negation modulo 3. -/
def neg : F3 → F3
  | zero => zero
  | one  => two
  | two  => one

/-- Inversion modulo 3 (1⁻¹ = 1, 2⁻¹ = 2 since 2 * 2 = 1, 0⁻¹ = 0). -/
def inv : F3 → F3
  | zero => zero
  | one  => one
  | two  => two

instance : Add F3 := ⟨F3.add⟩
instance : Mul F3 := ⟨F3.mul⟩
instance : Neg F3 := ⟨F3.neg⟩
instance : Sub F3 := ⟨fun a b => F3.add a (F3.neg b)⟩
instance : Inv F3 := ⟨F3.inv⟩
instance : Div F3 := ⟨fun a b => F3.mul a (F3.inv b)⟩

/-- Full finite universe of 𝔽₃. -/
def all : List F3 := [zero, one, two]

instance : ComputableField F3 where
  all := F3.all
  char := 3

/-- Executable field law checker for 𝔽₃ (computational reflection). -/
def checkLaws : Bool :=
  let elts := F3.all
  elts.all (fun a => elts.all (fun b => (a + b == b + a))) &&
  elts.all (fun a => elts.all (fun b => elts.all (fun c => ((a + b) + c == a + (b + c))))) &&
  elts.all (fun a => (a + 0 == a)) &&
  elts.all (fun a => (a + (-a) == 0)) &&
  elts.all (fun a => elts.all (fun b => (a * b == b * a))) &&
  elts.all (fun a => elts.all (fun b => elts.all (fun c => ((a * b) * c == a * (b * c))))) &&
  elts.all (fun a => (a * 1 == a)) &&
  elts.all (fun a => elts.all (fun b => elts.all (fun c => (a * (b + c) == (a * b) + (a * c))))) &&
  elts.all (fun a => if a == 0 then true else (a * a⁻¹ == 1))

-- DFT sanity check at compile-time via kernel reflection
#guard F3.checkLaws = true
#guard (1 + 1 : F3) = 2
#guard (1 + 2 : F3) = 0
#guard (2 * 2 : F3) = 1
#guard (- (1 : F3)) = 2

end F3

end Realizations
