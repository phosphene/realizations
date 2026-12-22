import Realizations

/-!
# UnitTests.Unit.Affine (Tier 2 — Affine Chart Descent & Parallelism Unit Oracles)

Exercises every primitive operation and partition invariant of `Realizations.AffineChart`:
- Round-trip `toAffine (toProjective a) = some a` over all `A²(F)`
- Ideal vs. ordinary partition (`q²` affine points, `q + 1` ideal points, `q² + q` affine lines)
- Ideal points return `toAffine = none` and `isAtInfinity = true`
- `incidentAffineBool` agrees with `incidentBool ∘ toProjective`
- Parallelism forms an equivalence relation partitioning affine lines into classes of size `q`
-/

namespace UnitTests.Unit.Affine

open Realizations
open Realizations.ProjectivePlane
open Realizations.AffineChart

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"[UNIT FAIL] {label}"

private def allAffinePoints (F : Type) [FiniteComputableField F] : List (AffinePoint F) :=
  let elts := FiniteComputableField.all (F := F)
  elts.flatMap fun x => elts.map fun y => ⟨x, y⟩

private def checkAffinePrimitives (F : Type) [FiniteComputableField F] : Bool :=
  let q := FiniteComputableField.char (F := F)
  let pts := allPoints F
  let lns := allLines F
  let affPts := allAffinePoints F
  let idealPts := pts.filter isAtInfinity
  let ordPts := pts.filter (fun p => !isAtInfinity p)
  let affLns := lns.filter (fun l => l != lineAtInfinity (F := F))
  (affPts.length == q * q) &&
  (ordPts.length == q * q) &&
  (idealPts.length == q + 1) &&
  (affLns.length == q * q + q) &&
  idealPts.all (fun p => (toAffine p).isNone) &&
  ordPts.all (fun p => (toAffine p).isSome) &&
  affPts.all (fun a => toAffine (toProjective a) == some a) &&
  affPts.all (fun a => affLns.all (fun l =>
    incidentAffineBool a l == incidentBool (toProjective a) l)) &&
  affLns.all (fun l =>
    isParallel l l &&
    (affLns.filter fun m => isParallel l m).length == q)

-- Compile-time Tier 2 `#guard` unit oracles
#guard checkAffinePrimitives F2 = true
#guard checkAffinePrimitives F3 = true
#guard checkAffinePrimitives F5 = true

/-- Runtime Tier 2 unit suite for affine chart descent across `F2`, `F3`, `F5`. -/
def runAffineUnitTests : IO Unit := do
  assertTrue "A²(F2) descent, round-trip & parallel partition (4 pts, 6 lines, classes of 2)" (checkAffinePrimitives F2)
  assertTrue "A²(F3) descent, round-trip & parallel partition (9 pts, 12 lines, classes of 3)" (checkAffinePrimitives F3)
  assertTrue "A²(F5) descent, round-trip & parallel partition (25 pts, 30 lines, classes of 5)" (checkAffinePrimitives F5)
  IO.println "  ✔ Tier 2 Unit (AffineChart): round-trip, ideal partition & parallel classes passed (F2, F3, F5)"

end UnitTests.Unit.Affine
