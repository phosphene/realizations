import Plausible
import Realizations
import UnitTests.Properties.Harness

/-!
# UnitTests.Properties.MoultonProps (Tier 3a — Bounded-Rational `Plausible` PBT on `ℳ(ℚ)`)

Bounded reduced-rational generators (`SampleMoultonPoint`, `SampleMoultonLine`) exercising
`moultonJoin`, `moultonMeet`, `moultonIncidentBool`, and `isReduced` closure across affine,
bent negative-slope, vertical, and ideal points/lines of the Rational Moulton Plane `ℳ(ℚ)`.
-/

namespace UnitTests.Properties

open Plausible
open Realizations Realizations.Rational Realizations.Moulton

private def smallMoultonRats : List Realizations.Rational :=
  (List.range 9).flatMap fun (ni : Nat) =>
    let n : Int := Int.ofNat ni - (4 : Int)
    (List.range 4).map fun (di : Nat) => Rational.mkNormalized n (di + 1)

private def pickMRat : Gen Realizations.Rational := do
  let k ← Arbitrary.arbitrary (α := Nat)
  return smallMoultonRats.getD (k % smallMoultonRats.length.max 1) Rational.zero

/-- Bounded reduced point sample in `ℳ(ℚ)`. -/
structure SampleMoultonPoint where
  val : MoultonPoint
  deriving DecidableEq, Repr

instance : Shrinkable SampleMoultonPoint where
  shrink _ := []

instance : Arbitrary SampleMoultonPoint where
  arbitrary := do
    let tag ← Arbitrary.arbitrary (α := Nat)
    match tag % 7 with
    | 0 => return ⟨.idealVertical⟩
    | 1 => return ⟨.idealSlope (← pickMRat)⟩
    | _ => return ⟨.affine (← pickMRat) (← pickMRat)⟩

/-- Bounded reduced line sample in `ℳ(ℚ)`. -/
structure SampleMoultonLine where
  val : MoultonLine
  deriving DecidableEq, Repr

instance : Shrinkable SampleMoultonLine where
  shrink _ := []

instance : Arbitrary SampleMoultonLine where
  arbitrary := do
    let tag ← Arbitrary.arbitrary (α := Nat)
    match tag % 7 with
    | 0 => return ⟨.lineAtInfinity⟩
    | 1 => return ⟨.vertical (← pickMRat)⟩
    | _ => return ⟨.sloped (← pickMRat) (← pickMRat)⟩

/-- Runs all Tier 3a randomized property tests on the Rational Moulton Plane `ℳ(ℚ)`. -/
def runMoultonPropertyTests : IO Unit := do
  assertPlausible "ℳ(ℚ) moultonJoin produces a reduced line incident with both distinct points"
    (∀ p q : SampleMoultonPoint, p.val ≠ q.val →
      (match moultonJoin p.val q.val with
       | some l => MoultonLine.isReduced l && moultonIncidentBool p.val l && moultonIncidentBool q.val l
       | none => false) = true)
    (numInst := 150)

  assertPlausible "ℳ(ℚ) moultonJoin is symmetric on distinct points"
    (∀ p q : SampleMoultonPoint, p.val ≠ q.val →
      (moultonJoin p.val q.val == moultonJoin q.val p.val) = true)
    (numInst := 150)

  assertPlausible "ℳ(ℚ) moultonMeet produces a reduced point incident with both distinct lines"
    (∀ l k : SampleMoultonLine, l.val ≠ k.val →
      (match moultonMeet l.val k.val with
       | some p => MoultonPoint.isReduced p && moultonIncidentBool p l.val && moultonIncidentBool p k.val
       | none => false) = true)
    (numInst := 150)

  assertPlausible "ℳ(ℚ) moultonMeet is symmetric on distinct lines"
    (∀ l k : SampleMoultonLine, l.val ≠ k.val →
      (moultonMeet l.val k.val == moultonMeet k.val l.val) = true)
    (numInst := 150)

end UnitTests.Properties
