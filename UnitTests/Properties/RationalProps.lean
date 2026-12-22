import Plausible
import Realizations
import UnitTests.Properties.Harness

/-!
# UnitTests.Properties.RationalProps (Tier 3a — Bounded-Rational `Plausible` PBT on ℙ²(ℚ))

Since ℚ is infinite, exhaustive finite-table `Spec` enumeration does not apply. Instead,
this suite supplies bounded reduced-rational generators (`SampleRational`, `SampleRatPoint`,
`SampleRatLine`) and checks algebraic field laws, `isReduced` closure, projective scaling
invariance, join/meet incidence, affine round-trips, von Staudt polarity laws, and
randomized Fano non-collinearity on ℙ²(ℚ).
-/

namespace UnitTests.Properties

open Plausible
open Realizations
open Realizations.Rational
open Realizations.ProjectivePlane
open Realizations.AffineChart
open Realizations.Conic

private def smallRationals : List Realizations.Rational :=
  (List.range 13).flatMap fun (ni : Nat) =>
    let n : Int := Int.ofNat ni - (6 : Int)
    (List.range 5).map fun (di : Nat) => Rational.mkNormalized n (di + 1)

private def pickRat : Gen Realizations.Rational := do
  let k ← Arbitrary.arbitrary (α := Nat)
  return smallRationals.getD (k % smallRationals.length.max 1) Rational.zero

/-- Bounded reduced rational sample in ℚ. -/
structure SampleRational where
  val : Realizations.Rational
  deriving DecidableEq, Repr

instance : Shrinkable SampleRational where
  shrink _ := []

instance : Arbitrary SampleRational where
  arbitrary := return ⟨← pickRat⟩

/-- Bounded canonical point sample in ℙ²(ℚ). -/
structure SampleRatPoint where
  val : PointCoordinates Realizations.Rational
  deriving DecidableEq, Repr

instance : Shrinkable SampleRatPoint where
  shrink _ := []

instance : Arbitrary SampleRatPoint where
  arbitrary := do
    let tag ← Arbitrary.arbitrary (α := Nat)
    match tag % 7 with
    | 0 => return ⟨⟨0, 0, 1⟩⟩
    | 1 => return ⟨⟨0, 1, ← pickRat⟩⟩
    | _ => return ⟨⟨1, ← pickRat, ← pickRat⟩⟩

/-- Bounded canonical line sample in ℙ²(ℚ). -/
structure SampleRatLine where
  val : LineCoordinates Realizations.Rational
  deriving DecidableEq, Repr

instance : Shrinkable SampleRatLine where
  shrink _ := []

instance : Arbitrary SampleRatLine where
  arbitrary := do
    let tag ← Arbitrary.arbitrary (α := Nat)
    match tag % 7 with
    | 0 => return ⟨⟨0, 0, 1⟩⟩
    | 1 => return ⟨⟨0, 1, ← pickRat⟩⟩
    | _ => return ⟨⟨1, ← pickRat, ← pickRat⟩⟩

private def isNonDegenerateRatQuad (a b c d : PointCoordinates Realizations.Rational) : Bool :=
  [a, b, c, d].eraseDups.length == 4 &&
  !collinearBool a b c && !collinearBool a b d &&
  !collinearBool a c d && !collinearBool b c d

/-- Runs all Tier 3a randomized property tests on `Rational` and infinite ℙ²(ℚ). -/
def runRationalPropertyTests : IO Unit := do
  -- 1. `isReduced` closure & field laws on bounded ℚ
  assertPlausible "Rational arithmetic preserves isReduced"
    (∀ a b : SampleRational,
      (Rational.isReduced (a.val + b.val) && Rational.isReduced (a.val * b.val) &&
       Rational.isReduced (-a.val) && Rational.isReduced (a.val - b.val) &&
       Rational.isReduced (ComputableField.inv a.val) && Rational.isReduced (a.val / b.val)) = true)
  assertPlausible "Rational addition is commutative & associative"
    (∀ a b c : SampleRational,
      ((a.val + b.val == b.val + a.val) && ((a.val + b.val) + c.val == a.val + (b.val + c.val))) = true)
  assertPlausible "Rational multiplication distributes over addition"
    (∀ a b c : SampleRational,
      (a.val * (b.val + c.val) == a.val * b.val + a.val * c.val) = true)
  assertPlausible "Rational nonzero multiplicative inverse law"
    (∀ a : SampleRational, a.val ≠ 0 → (a.val * ComputableField.inv a.val == 1) = true)

  -- 2. Projective incidence, join/meet & affine chart laws on ℙ²(ℚ)
  assertPlausible "ℙ²(ℚ) incidence is invariant under nonzero rational scaling"
    (∀ (p : SampleRatPoint) (l : SampleRatLine) (s : SampleRational),
      s.val ≠ 0 →
      incidentBool ⟨s.val * p.val.x, s.val * p.val.y, s.val * p.val.z⟩ l.val = incidentBool p.val l.val)
  assertPlausible "ℙ²(ℚ) canonicalJoin passes through both distinct points"
    (∀ (p q : SampleRatPoint), p.val ≠ q.val →
      (match canonicalJoin p.val q.val with
       | some l => isCanonicalLine l && incidentBool p.val l && incidentBool q.val l
       | none => false) = true)
  assertPlausible "ℙ²(ℚ) canonicalMeet lies on both distinct lines"
    (∀ (l m : SampleRatLine), l.val ≠ m.val →
      (match canonicalMeet l.val m.val with
       | some p => isCanonicalPoint p && incidentBool p l.val && incidentBool p m.val
       | none => false) = true)
  assertPlausible "𝔸²(ℚ) ↪ ℙ²(ℚ) affine chart round-trip"
    (∀ (x y : SampleRational),
      (toAffine (toProjective (⟨x.val, y.val⟩ : AffinePoint Realizations.Rational)) == some ⟨x.val, y.val⟩) = true)

  -- 3. Von Staudt polarity involution & reciprocity on ℙ²(ℚ)
  assertPlausible "ℙ²(ℚ) unitPolarity involution & reciprocity"
    (∀ (p q : SampleRatPoint),
      (unitPolePoint (unitPolarLine p.val) == p.val &&
       (incidentBool p.val (unitPolarLine q.val) == incidentBool q.val (unitPolarLine p.val))) = true)

  -- 4. Randomized Fano diagonal non-collinearity on ℙ²(ℚ) (`char(ℚ) = 0 ≠ 2`)
  assertPlausible "ℙ²(ℚ) Fano diagonal points are non-collinear"
    (∀ (a b c d : SampleRatPoint),
      isNonDegenerateRatQuad a.val b.val c.val d.val = true →
      let p := meet (join a.val b.val) (join c.val d.val)
      let q := meet (join a.val c.val) (join b.val d.val)
      let r := meet (join a.val d.val) (join b.val c.val)
      collinearBool p q r = false)
    (numInst := 120)

end UnitTests.Properties
