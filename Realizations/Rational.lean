module

public import Realizations.Field

@[expose] public section

/-!
# Realizations.Rational (Layer 1c — Plain-Data Exact Rational Arithmetic in Pure `Init`)

Plain-data representation of rational numbers (`num : Int`, `den : Nat`) adhering strictly
to the Plain-Data Law: zero `Prop` fields, zero proofs/tactics, `0 noncomputable`.
All operations normalize outputs via Euclidean `Nat.gcd`; the extrinsic certified field
carrier `ReducedRational := { q : Rational // isReduced q = true }` lives in
`Proofs.Algebra.Rational`.
-/

namespace Realizations

/-- Plain-data rational fraction wire representation `num / den`. -/
structure Rational where
  num : Int
  den : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Rational

/-- Computable canonicality predicate: positive denominator coprime to `|num|`. -/
def isReduced (q : Rational) : Bool :=
  (q.den > 0) && (Nat.gcd q.num.natAbs q.den == 1)

/-- Total canonicalizing constructor reducing `(n, d)` by `gcd(|n|, d)` (`d = 0` or `n = 0` maps to `0/1`). -/
def mkNormalized (n : Int) (d : Nat) : Rational :=
  if d == 0 || decide (n = 0) then
    ⟨0, 1⟩
  else
    let g := Nat.gcd n.natAbs d
    ⟨n / (g : Int), d / g⟩

/-- Embed an integer `z` as the reduced rational `z / 1`. -/
def ofInt (z : Int) : Rational := ⟨z, 1⟩

/-- Rational zero `0 / 1`. -/
def zero : Rational := ⟨0, 1⟩

/-- Rational one `1 / 1`. -/
def one : Rational := ⟨1, 1⟩

/-- Exact reduced rational addition. -/
def add (p q : Rational) : Rational :=
  mkNormalized (p.num * (q.den : Int) + q.num * (p.den : Int)) (p.den * q.den)

/-- Exact reduced rational multiplication. -/
def mul (p q : Rational) : Rational :=
  mkNormalized (p.num * q.num) (p.den * q.den)

/-- Exact reduced rational negation. -/
def neg (p : Rational) : Rational :=
  mkNormalized (-p.num) p.den

/-- Exact reduced rational subtraction. -/
def sub (p q : Rational) : Rational :=
  add p (neg q)

/-- Total reduced rational inverse (`inv 0 = 0` by convention). -/
def inv (p : Rational) : Rational :=
  if decide (p.num = 0) || p.den == 0 then
    ⟨0, 1⟩
  else if p.num < 0 then
    mkNormalized (-(p.den : Int)) p.num.natAbs
  else
    mkNormalized (p.den : Int) p.num.natAbs

/-- Exact reduced rational division (`a / 0 = 0`). -/
def div (p q : Rational) : Rational :=
  mul p (inv q)

/-- Decidable order test `p ≤ q` (valid on positive denominators; prepares ordered geometry). -/
def leBool (p q : Rational) : Bool :=
  decide (p.num * (q.den : Int) ≤ q.num * (p.den : Int))

/-- Decidable strict order test `p < q` (valid on positive denominators). -/
def ltBool (p q : Rational) : Bool :=
  decide (p.num * (q.den : Int) < q.num * (p.den : Int))

instance : Zero Rational := ⟨Rational.zero⟩
instance : One Rational := ⟨Rational.one⟩
instance (n : Nat) : OfNat Rational n := ⟨Rational.ofInt (n : Int)⟩
instance : Add Rational := ⟨Rational.add⟩
instance : Mul Rational := ⟨Rational.mul⟩
instance : Neg Rational := ⟨Rational.neg⟩
instance : Sub Rational := ⟨Rational.sub⟩
instance : Div Rational := ⟨Rational.div⟩

instance : ComputableField Rational where
  decEq := inferInstance
  inv   := Rational.inv

end Rational

end Realizations
