import Plausible
import Realizations

/-!
# UnitTests.Properties.Generators (Tier 3 — Plausible `Arbitrary` & `Shrinkable` Instances)

Provides procedural generators and shrinkers for:
- Finite fields `F2`, `F3`, `F5`
- Raw coordinate records `PointCoordinates F`, `LineCoordinates F`, `AffinePoint F`
- Valid projective / affine samplers (`SamplePoint F`, `SampleLine F`, `SampleAffineLine F`)
  that sample uniformly over `allPoints`, `allLines`, and non-ideal affine lines.
-/

namespace UnitTests.Properties

open Plausible
open Realizations
open Realizations.ProjectivePlane
open Realizations.AffineChart

private def pickFromList {α : Type} [Inhabited α] (xs : List α) : Gen α := do
  let k ← Arbitrary.arbitrary (α := Nat)
  return xs.getD (k % xs.length.max 1) default

instance : Shrinkable F2 where
  shrink
    | .zero => []
    | .one  => [.zero]

instance : Arbitrary F2 where
  arbitrary := pickFromList F2.all

instance : Shrinkable F3 where
  shrink
    | .zero => []
    | .one  => [.zero]
    | .two  => [.zero, .one]

instance : Arbitrary F3 where
  arbitrary := pickFromList F3.all

instance : Shrinkable F5 where
  shrink
    | .zero  => []
    | .one   => [.zero]
    | .two   => [.zero, .one]
    | .three => [.zero, .one, .two]
    | .four  => [.zero, .one, .two, .three]

instance : Arbitrary F5 where
  arbitrary := pickFromList F5.all

instance {F : Type} [Shrinkable F] : Shrinkable (PointCoordinates F) where
  shrink p :=
    (Shrinkable.shrink p.x).map (fun x => { p with x := x }) ++
    (Shrinkable.shrink p.y).map (fun y => { p with y := y }) ++
    (Shrinkable.shrink p.z).map (fun z => { p with z := z })

instance {F : Type} [Arbitrary F] : Arbitrary (PointCoordinates F) where
  arbitrary := return ⟨← Arbitrary.arbitrary, ← Arbitrary.arbitrary, ← Arbitrary.arbitrary⟩

instance {F : Type} [Shrinkable F] : Shrinkable (LineCoordinates F) where
  shrink l :=
    (Shrinkable.shrink l.a).map (fun a => { l with a := a }) ++
    (Shrinkable.shrink l.b).map (fun b => { l with b := b }) ++
    (Shrinkable.shrink l.c).map (fun c => { l with c := c })

instance {F : Type} [Arbitrary F] : Arbitrary (LineCoordinates F) where
  arbitrary := return ⟨← Arbitrary.arbitrary, ← Arbitrary.arbitrary, ← Arbitrary.arbitrary⟩

instance {F : Type} [Shrinkable F] : Shrinkable (AffinePoint F) where
  shrink p :=
    (Shrinkable.shrink p.X).map (fun x => { p with X := x }) ++
    (Shrinkable.shrink p.Y).map (fun y => { p with Y := y })

instance {F : Type} [Arbitrary F] : Arbitrary (AffinePoint F) where
  arbitrary := return ⟨← Arbitrary.arbitrary, ← Arbitrary.arbitrary⟩

/-- Wrapper sampling uniformly from canonical points in `allPoints F`. -/
structure SamplePoint (F : Type) where
  val : PointCoordinates F
  deriving DecidableEq, Repr

instance {F : Type} [ComputableField F] : Shrinkable (SamplePoint F) where
  shrink _ := []

instance {F : Type} [FiniteComputableField F] : Arbitrary (SamplePoint F) where
  arbitrary := do
    let p ← pickFromList (allPoints F)
    return ⟨p⟩

/-- Wrapper sampling uniformly from canonical lines in `allLines F`. -/
structure SampleLine (F : Type) where
  val : LineCoordinates F
  deriving DecidableEq, Repr

instance {F : Type} [ComputableField F] : Shrinkable (SampleLine F) where
  shrink _ := []

instance {F : Type} [FiniteComputableField F] : Arbitrary (SampleLine F) where
  arbitrary := do
    let l ← pickFromList (allLines F)
    return ⟨l⟩

/-- Wrapper sampling uniformly from ordinary affine lines (`l ≠ H_∞`). -/
structure SampleAffineLine (F : Type) where
  val : LineCoordinates F
  deriving DecidableEq, Repr

instance {F : Type} [ComputableField F] : Shrinkable (SampleAffineLine F) where
  shrink _ := []

instance {F : Type} [FiniteComputableField F] : Arbitrary (SampleAffineLine F) where
  arbitrary := do
    let affLns := (allLines F).filter (fun l => l != lineAtInfinity (F := F))
    let l ← pickFromList affLns
    return ⟨l⟩

end UnitTests.Properties
