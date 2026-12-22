import Spec
import Realizations
import UnitTests.Unit.SpecAndCanonical

/-!
# UnitTests.Unit.Configurations (Tier 2 — Desargues, Pappus & Conic Trichotomy Oracles)

Exercises `Spec.Configurations` (`checkDesargues`, `checkPappus`, `classifyConicLine`)
and `Realizations.Conic` (`unitConicBool`, `tangentLineAt`, circular points at infinity).
-/

namespace UnitTests.Unit.Configurations

open Spec
open Spec.FiniteIncidence
open Realizations
open Realizations.ProjectivePlane
open Realizations.AffineChart
open Realizations.Conic
open UnitTests.Unit.SpecAndCanonical

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"[UNIT FAIL] {label}"

private def checkPappusF3 : Bool :=
  let S := mkRealizationSpec F3
  S.checkPappus ⟨0, 1, 0⟩ ⟨1, 0, 0⟩
    ⟨1, 0, 0⟩ ⟨1, 0, 1⟩ ⟨1, 0, 2⟩
    ⟨0, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, 1, 2⟩

private def checkDesarguesF3 : Bool :=
  let S := mkRealizationSpec F3
  -- Center O=[0:0:1], rays x=0, y=0, x-y=0; non-degenerate triangles ABC and A'B'C'
  S.checkDesargues
    ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ ⟨1, 1, 1⟩
    ⟨0, 1, 1⟩ ⟨1, 0, 2⟩ ⟨1, 1, 2⟩
    ⟨0, 0, 1⟩

private def checkConicF5 : Bool :=
  let S := mkRealizationSpec F5
  let pts := unitConicPoints F5
  let ideal := idealConicPoints F5
  let tangents := S.lns.filter fun l => S.classifyConicLine unitConicBool l == .tangent
  let secants  := S.lns.filter fun l => S.classifyConicLine unitConicBool l == .secant
  let exterior := S.lns.filter fun l => S.classifyConicLine unitConicBool l == .exterior
  (pts.length == 6) &&
  (ideal.length == 2) &&
  (ideal.contains circularPointPosF5) &&
  (ideal.contains circularPointNegF5) &&
  (tangents.length == 6) &&
  (secants.length == 15) &&
  (exterior.length == 10) &&
  (S.conicLineCounts unitConicBool == (10, 6, 15)) &&
  (S.classifyConicLine unitConicBool (lineAtInfinity (F := F5)) == .secant) &&
  pts.all (fun p =>
    match normalizeLine (tangentLineAt p) with
    | some tl => S.classifyConicLine unitConicBool tl == .tangent && incidentBool p tl
    | none    => false)

private def checkUnitPolarity (F : Type) [FiniteComputableField F] : Bool :=
  let pts := allPoints F
  let lns := allLines F
  pts.all (fun p => isCanonicalLine (unitPolarLine p) && unitPolePoint (unitPolarLine p) == p) &&
  lns.all (fun l => isCanonicalPoint (unitPolePoint l) && unitPolarLine (unitPolePoint l) == l) &&
  pts.all (fun p => pts.all (fun q => incidentBool p (unitPolarLine q) == incidentBool q (unitPolarLine p))) &&
  pts.all (fun p => incidentBool p (unitPolarLine p) == unitConicBool p)

-- Compile-time Tier 2 `#guard` oracles
#guard checkPappusF3 = true
#guard checkDesarguesF3 = true
#guard checkConicF5 = true
#guard checkUnitPolarity F2 = true
#guard checkUnitPolarity F3 = true
#guard checkUnitPolarity F5 = true

/-- Runtime Tier 2 unit suite for Desargues, Pappus, `F5` conic trichotomy, and unit polarity. -/
def runConfigurationUnitTests : IO Unit := do
  assertTrue "P²(F3) Pappus hexagon check" checkPappusF3
  assertTrue "P²(F3) Desargues perspective triangles check" checkDesarguesF3
  assertTrue "P²(F5) unit conic (6 pts, 2 circular ideal pts, 6 tangents / 15 secants / 10 exterior)" checkConicF5
  assertTrue "P²(F2/F3/F5) unitPolarity involution, reciprocity & unitConicBool equivalence"
    (checkUnitPolarity F2 && checkUnitPolarity F3 && checkUnitPolarity F5)
  IO.println "  ✔ Tier 2 Unit (Configurations, Conic & Polarity): Desargues, Pappus (F3), F5 conic (6/15/10) & unitPolarity passed"

end UnitTests.Unit.Configurations
