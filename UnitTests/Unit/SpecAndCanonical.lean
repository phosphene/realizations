import Spec
import Realizations

/-!
# UnitTests.Unit.SpecAndCanonical (Tier 2 — Sovereign `Spec/` & `Realizations.Canonical` Oracles)

Exercises:
1. Top-level `Spec.FiniteIncidence`, `Spec.FiniteAffineDescent`, `Spec.dual`,
   `Spec.checkProjectivePlane`, and `Spec.checkFanoQuad` over `F2`, `F3`, `F5`.
2. Proof-free `Realizations.Canonical` (`isCanonicalPoint`, `isCanonicalLine`, `normalizeLine`,
   `canonicalJoin`, `canonicalMeet`, `dualPoint`, `dualLine` involution).
-/

namespace UnitTests.Unit.SpecAndCanonical

open Spec
open Realizations
open Realizations.ProjectivePlane
open Realizations.AffineChart

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"[UNIT FAIL] {label}"

/-- Build a `Spec.FiniteIncidence` directly from `Realizations`'s canonical lists. -/
def mkRealizationSpec (F : Type) [FiniteComputableField F] :
    FiniteIncidence (PointCoordinates F) (LineCoordinates F) where
  pts := allPoints F
  lns := allLines F
  inc := incidentBool

/-- Build a `Spec.FiniteAffineDescent` using `H_∞ : [0:0:1]`. -/
def mkRealizationAffineSpec (F : Type) [FiniteComputableField F] :
    FiniteAffineDescent (PointCoordinates F) (LineCoordinates F) where
  plane     := mkRealizationSpec F
  idealLine := lineAtInfinity (F := F)

private def checkCanonicalAndSpec (F : Type) [FiniteComputableField F] (expectFano : Bool) : Bool :=
  let S := mkRealizationSpec F
  let D := mkRealizationAffineSpec F
  let a : PointCoordinates F := ⟨1, 0, 0⟩
  let b : PointCoordinates F := ⟨0, 1, 0⟩
  let c : PointCoordinates F := ⟨0, 0, 1⟩
  let d : PointCoordinates F := ⟨1, 1, 1⟩
  let q := FiniteComputableField.char (F := F)
  (!isCanonicalPoint (⟨0, 0, 0⟩ : PointCoordinates F)) &&
  (!isCanonicalLine (⟨0, 0, 0⟩ : LineCoordinates F)) &&
  S.pts.all (fun p => isCanonicalPoint p && (dualLine (dualPoint p) == p) && (canonicalJoin p p).isNone) &&
  S.lns.all (fun l => isCanonicalLine l && (dualPoint (dualLine l) == l) && (canonicalMeet l l).isNone) &&
  S.pts.all (fun p => S.lns.all (fun l => incidentBool p l == S.dual.inc l p)) &&
  S.checkProjectivePlane a b c d &&
  S.dual.checkProjectivePlane (dualPoint a) (dualPoint b) (dualPoint c) (dualPoint d) &&
  (S.checkFanoQuad a b c d == expectFano) &&
  (D.affinePoints.length == q * q) &&
  (D.idealPoints.length == q + 1) &&
  (D.affineLines.length == q * q + q)

/-- Exhaustive check: all 168 ordered complete quadrangles in `P²(F2)` refute Fano's axiom. -/
private def checkAllF2QuadsRefuteFano : Bool :=
  let S := mkRealizationSpec F2
  let quads := S.pts.flatMap fun a => S.pts.flatMap fun b =>
    S.pts.flatMap fun c => S.pts.map fun d => (a, b, c, d)
  let valid := quads.filter fun (a, b, c, d) => S.checkFrame a b c d
  (valid.length == 168) && valid.all (fun (a, b, c, d) => !S.checkFanoQuad a b c d)

-- Compile-time Tier 2 `#guard` oracles (`F2` refutes Fano on all 168 quadrangles; `F3` satisfies Fano)
#guard checkCanonicalAndSpec F2 false = true
#guard checkCanonicalAndSpec F3 true = true
#guard checkAllF2QuadsRefuteFano = true

/-- Runtime Tier 2 unit suite covering `Spec/` and `Realizations.Canonical` across `F2`, `F3`, `F5`. -/
def runSpecAndCanonicalTests : IO Unit := do
  assertTrue "Spec + Canonical over F2 (ProjectivePlane, dual, Fano = false)" (checkCanonicalAndSpec F2 false)
  assertTrue "All 168 ordered quadrangles in P²(F2) refute Fano" checkAllF2QuadsRefuteFano
  assertTrue "Spec + Canonical over F3 (ProjectivePlane, dual, Fano = true)" (checkCanonicalAndSpec F3 true)
  assertTrue "Spec + Canonical over F5 (ProjectivePlane, dual, Fano = true)" (checkCanonicalAndSpec F5 true)
  IO.println "  ✔ Tier 2 Unit (Spec & Canonical): FiniteIncidence, dual, 168 F2 quadrangles, checkProjectivePlane & checkFanoQuad passed (F2, F3, F5)"

end UnitTests.Unit.SpecAndCanonical
