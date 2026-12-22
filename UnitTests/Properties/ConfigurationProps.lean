import Plausible
import Spec
import Realizations
import UnitTests.Properties.Harness
import UnitTests.Properties.Generators
import UnitTests.Unit.SpecAndCanonical

/-!
# UnitTests.Properties.ConfigurationProps (Tier 3 — Zero-Discard Desargues, Pappus & Conic PBT)

Procedural zero-discard `Plausible` generators for:
1. Valid Pappus hexagon configurations in `P²(F3)` and `P²(F5)`.
2. Valid perspective-triangle Desargues configurations in `P²(F3)` and `P²(F5)`.
3. Active falsification confirming lines in `P²(F5)` need not meet the unit conic (exterior lines).
-/

namespace UnitTests.Properties

open Plausible
open Spec
open Spec.FiniteIncidence
open Realizations
open Realizations.ProjectivePlane
open Realizations.Conic
open UnitTests.Unit.SpecAndCanonical

private def pickNat (bound : Nat) : Gen Nat := do
  let k ← Arbitrary.arbitrary (α := Nat)
  return k % bound.max 1

private def pickDistinct3 {α : Type} [DecidableEq α] [Inhabited α] (xs : List α) : Gen (α × α × α) := do
  let i ← pickNat xs.length
  let a := xs.getD i default
  let xs1 := xs.filter (· != a)
  let j ← pickNat xs1.length
  let b := xs1.getD j default
  let xs2 := xs1.filter (· != b)
  let k ← pickNat xs2.length
  let c := xs2.getD k default
  return (a, b, c)

private def pickDistinct2 {α : Type} [DecidableEq α] [Inhabited α] (xs : List α) : Gen (α × α) := do
  let i ← pickNat xs.length
  let a := xs.getD i default
  let xs1 := xs.filter (· != a)
  let j ← pickNat xs1.length
  let b := xs1.getD j default
  return (a, b)

/-- Procedurally generated valid Pappus configuration (0 discarded samples). -/
structure SamplePappus (F : Type) where
  l  : LineCoordinates F
  m  : LineCoordinates F
  a1 : PointCoordinates F
  a2 : PointCoordinates F
  a3 : PointCoordinates F
  b1 : PointCoordinates F
  b2 : PointCoordinates F
  b3 : PointCoordinates F
  deriving DecidableEq, Repr

instance {F : Type} [ComputableField F] : Shrinkable (SamplePappus F) where
  shrink _ := []

instance {F : Type} [FiniteComputableField F] : Arbitrary (SamplePappus F) where
  arbitrary := do
    let S := mkRealizationSpec F
    let (l, m) ← pickDistinct2 S.lns
    let ptsL := (S.pointsOnLine l).filter (fun p => !S.inc p m)
    let ptsM := (S.pointsOnLine m).filter (fun p => !S.inc p l)
    let (a1, a2, a3) ← pickDistinct3 ptsL
    let (b1, b2, b3) ← pickDistinct3 ptsM
    return ⟨l, m, a1, a2, a3, b1, b2, b3⟩

/-- Procedurally generated valid point-perspective Desargues configuration (0 discarded samples). -/
structure SampleDesargues (F : Type) where
  a1 : PointCoordinates F
  b1 : PointCoordinates F
  c1 : PointCoordinates F
  a2 : PointCoordinates F
  b2 : PointCoordinates F
  c2 : PointCoordinates F
  o  : PointCoordinates F
  deriving DecidableEq, Repr

instance {F : Type} [ComputableField F] : Shrinkable (SampleDesargues F) where
  shrink _ := []

instance {F : Type} [FiniteComputableField F] : Arbitrary (SampleDesargues F) where
  arbitrary := do
    let S := mkRealizationSpec F
    let idxO ← pickNat S.pts.length
    let o := S.pts.getD idxO default
    let rays := S.linesThroughPoint o
    let (la, lb, lc) ← pickDistinct3 rays
    let (a1, a2) ← pickDistinct2 ((S.pointsOnLine la).filter (· != o))
    let (b1, b2) ← pickDistinct2 ((S.pointsOnLine lb).filter (· != o))
    -- Pick c1 off line a1b1 and c2 off line a2b2 so both triangles are guaranteed non-degenerate
    let cands1 := ((S.pointsOnLine lc).filter (· != o)).filter (fun c => !S.collinear a1 b1 c)
    let idxC1 ← pickNat cands1.length
    let c1 := cands1.getD idxC1 default
    let cands2 := (((S.pointsOnLine lc).filter (· != o)).filter (· != c1)).filter
      (fun c => !S.collinear a2 b2 c)
    let idxC2 ← pickNat cands2.length
    let c2 := cands2.getD idxC2 default
    return ⟨a1, b1, c1, a2, b2, c2, o⟩

/-- Runs Tier 3 `Plausible` Desargues, Pappus, and Conic property + falsification tests. -/
def runConfigurationPropertyTests : IO Unit := do
  let specF3 := mkRealizationSpec F3
  let specF5 := mkRealizationSpec F5

  assertPlausible "P²(F3) Pappus's Hexagon Theorem (zero-discard generator)"
    (∀ cfg : SamplePappus F3,
      specF3.checkPappus cfg.l cfg.m cfg.a1 cfg.a2 cfg.a3 cfg.b1 cfg.b2 cfg.b3 = true)
  assertPlausible "P²(F5) Pappus's Hexagon Theorem (zero-discard generator)"
    (∀ cfg : SamplePappus F5,
      specF5.checkPappus cfg.l cfg.m cfg.a1 cfg.a2 cfg.a3 cfg.b1 cfg.b2 cfg.b3 = true)

  assertPlausible "P²(F3) Desargues's Perspective Triangle Theorem"
    (∀ cfg : SampleDesargues F3,
      specF3.checkTriangle cfg.a1 cfg.b1 cfg.c1 = true →
      specF3.checkTriangle cfg.a2 cfg.b2 cfg.c2 = true →
      specF3.checkDesargues cfg.a1 cfg.b1 cfg.c1 cfg.a2 cfg.b2 cfg.c2 cfg.o = true)
  assertPlausible "P²(F5) Desargues's Perspective Triangle Theorem"
    (∀ cfg : SampleDesargues F5,
      specF5.checkTriangle cfg.a1 cfg.b1 cfg.c1 = true →
      specF5.checkTriangle cfg.a2 cfg.b2 cfg.c2 = true →
      specF5.checkDesargues cfg.a1 cfg.b1 cfg.c1 cfg.a2 cfg.b2 cfg.c2 cfg.o = true)

  assertFalsified "Lines in P²(F5) need not meet unit conic x² + y² = z² (exterior lines exist)"
    (∀ l : SampleLine F5, (specF5.conicIntersections unitConicBool l.val).length ≥ 1)

end UnitTests.Properties
