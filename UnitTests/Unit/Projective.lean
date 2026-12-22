import Realizations

/-!
# UnitTests.Unit.Projective (Tier 2 — Projective Plane Primitive Unit & Degree Oracles)

Exercises every primitive operation and combinatorial invariant of `Realizations.ProjectivePlane`:
- Zero-triple rejection (`isNonZero`, `normalize ⟨0,0,0⟩ = none`)
- Normalization idempotence and scaling invariance (`normalize (λ·p) = normalize p`)
- Degenerate self-join and self-meet (`join p p = 0`, `meet l l = 0`)
- Cardinality `q² + q + 1` and regularity (`q + 1` points per line, `q + 1` lines per point)
-/

namespace UnitTests.Unit.Projective

open Realizations
open Realizations.ProjectivePlane

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"[UNIT FAIL] {label}"

private def scalePoint {F : Type} [ComputableField F] (s : F) (p : PointCoordinates F) : PointCoordinates F :=
  ⟨s * p.x, s * p.y, s * p.z⟩

private def checkProjectivePrimitives (F : Type) [FiniteComputableField F] : Bool :=
  let q := FiniteComputableField.char (F := F)
  let expectedCount := q * q + q + 1
  let expectedDeg := q + 1
  let zeroPt : PointCoordinates F := ⟨0, 0, 0⟩
  let zeroLn : LineCoordinates F := ⟨0, 0, 0⟩
  let pts := allPoints F
  let lns := allLines F
  let nonZeroScalars := (FiniteComputableField.all (F := F)).filter (fun s => s != 0)
  (!isNonZero zeroPt) &&
  (normalize zeroPt == none) &&
  (pts.length == expectedCount) &&
  (lns.length == expectedCount) &&
  pts.all (fun p =>
    isNonZero p &&
    (normalize p == some p) &&
    (join p p == zeroLn) &&
    nonZeroScalars.all (fun s => normalize (scalePoint s p) == some p)) &&
  lns.all (fun l => meet l l == zeroPt) &&
  lns.all (fun l => (pts.filter fun p => incidentBool p l).length == expectedDeg) &&
  pts.all (fun p => (lns.filter fun l => incidentBool p l).length == expectedDeg)

-- Compile-time Tier 2 `#guard` unit oracles
#guard checkProjectivePrimitives F2 = true
#guard checkProjectivePrimitives F3 = true
#guard checkProjectivePrimitives F5 = true

/-- Runtime Tier 2 unit suite for projective plane primitives across `F2`, `F3`, `F5`. -/
def runProjectiveUnitTests : IO Unit := do
  assertTrue "P²(F2) primitives, scaling invariance & degree 3" (checkProjectivePrimitives F2)
  assertTrue "P²(F3) primitives, scaling invariance & degree 4" (checkProjectivePrimitives F3)
  assertTrue "P²(F5) primitives, scaling invariance & degree 6" (checkProjectivePrimitives F5)
  IO.println "  ✔ Tier 2 Unit (ProjectivePlane): normalize, scaling, degenerate join/meet & (q+1)-regularity passed (F2, F3, F5)"

end UnitTests.Unit.Projective
