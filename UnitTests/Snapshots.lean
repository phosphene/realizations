import Spec
import Realizations

/-!
# UnitTests.Snapshots (Tier 1 — Compile-Time `#guard_msgs` & Negative Elaboration Guards)

Locks exact `#eval` representations via `#guard_msgs` and verifies expected kernel proof
rejections via `fail_if_success` (preventing silent semantic drift or vacuous checks).
-/

namespace UnitTests.Snapshots

open Realizations
open Realizations.ProjectivePlane
open Realizations.AffineChart

/-- info: some { x := Realizations.F3.one, y := Realizations.F3.two, z := Realizations.F3.zero } -/
#guard_msgs in
#eval normalize (⟨2, 1, 0⟩ : PointCoordinates F3)

/-- info: none -/
#guard_msgs in
#eval normalize (⟨0, 0, 0⟩ : PointCoordinates F5)

/-- info: some { X := Realizations.F5.two, Y := Realizations.F5.four } -/
#guard_msgs in
#eval toAffine (⟨4, 3, 2⟩ : PointCoordinates F5)

/-- info: none -/
#guard_msgs in
#eval toAffine (⟨1, 0, 0⟩ : PointCoordinates F2)

/-- info: true -/
#guard_msgs in
#eval isParallel (⟨0, 1, 0⟩ : LineCoordinates F2) (⟨0, 1, 1⟩ : LineCoordinates F2)

-- Negative elaboration guard 1: kernel `decide` rejects non-collinearity of Fano diagonals (CHAR-001)
example : True := by
  fail_if_success
    (have : collinearBool (⟨1, 1, 0⟩ : PointCoordinates F2) ⟨1, 0, 1⟩ ⟨0, 1, 1⟩ = false := by decide)
  trivial

-- Negative elaboration guard 2: kernel `decide` rejects collinearity of F3 diagonals (CHAR-002)
example : True := by
  fail_if_success
    (have : collinearBool (⟨2, 2, 0⟩ : PointCoordinates F3) ⟨1, 0, 1⟩ ⟨0, 1, 1⟩ = true := by decide)
  trivial

-- Negative elaboration guard 3: kernel `decide` rejects descending ideal point [1:0:0] to A²
example : True := by
  fail_if_success
    (have : (toAffine (⟨1, 0, 0⟩ : PointCoordinates F2)).isSome = true := by decide)
  trivial

/-- info: some { a := Realizations.F3.zero, b := Realizations.F3.zero, c := Realizations.F3.one } -/
#guard_msgs in
#eval canonicalJoin (⟨1, 0, 0⟩ : PointCoordinates F3) ⟨0, 1, 0⟩

-- Negative elaboration guard 4: kernel `decide` rejects zero triple as canonical point
example : True := by
  fail_if_success
    (have : isCanonicalPoint (⟨0, 0, 0⟩ : PointCoordinates F2) = true := by decide)
  trivial

/-- info: false -/
#guard_msgs in
#eval (Spec.FiniteIncidence.mk (allPoints F2) (allLines F2) incidentBool).checkFanoQuad
  ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ⟨1, 1, 1⟩

/-- info: true -/
#guard_msgs in
#eval (Spec.FiniteIncidence.mk (allPoints F3) (allLines F3) incidentBool).checkFanoQuad
  ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ⟨1, 1, 1⟩

/-- info: true -/
#guard_msgs in
#eval (Spec.FiniteIncidence.mk (allPoints F3) (allLines F3) incidentBool).checkPappus
  ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ ⟨1, 0, 1⟩ ⟨1, 0, 2⟩ ⟨0, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, 1, 2⟩

/-- info: Spec.FiniteIncidence.ConicLineKind.secant -/
#guard_msgs in
#eval (Spec.FiniteIncidence.mk (allPoints F5) (allLines F5) incidentBool).classifyConicLine
  Conic.unitConicBool (lineAtInfinity (F := F5))

/-- info: Spec.FiniteIncidence.ConicLineKind.tangent -/
#guard_msgs in
#eval (Spec.FiniteIncidence.mk (allPoints F5) (allLines F5) incidentBool).classifyConicLine
  Conic.unitConicBool ⟨1, 0, 4⟩

/-- info: Spec.FiniteIncidence.ConicLineKind.exterior -/
#guard_msgs in
#eval (Spec.FiniteIncidence.mk (allPoints F5) (allLines F5) incidentBool).classifyConicLine
  Conic.unitConicBool ⟨0, 1, 2⟩

end UnitTests.Snapshots
