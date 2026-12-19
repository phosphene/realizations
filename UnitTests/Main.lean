import Realizations

open Realizations
open Realizations.ProjectivePlane
open Realizations.AffineChart

def main : IO Unit := do
  IO.println "=== Realizations Test Runner ==="
  
  -- 1. Fano Plane Point and Line Counts
  let f2Pts := allPoints F2
  let f2Lines := allLines F2
  IO.println s!"P²(𝔽₂) total points: {f2Pts.length} (expected 7)"
  IO.println s!"P²(𝔽₂) total lines:  {f2Lines.length} (expected 7)"
  if f2Pts.length != 7 || f2Lines.length != 7 then
    throw <| IO.userError "Fano plane point/line count mismatch!"

  -- 2. CHAR-001 Verification: Diagonal collinearity in Fano plane
  let A : Point3 F2 := ⟨1, 0, 0⟩
  let B : Point3 F2 := ⟨0, 1, 0⟩
  let C : Point3 F2 := ⟨0, 0, 1⟩
  let D : Point3 F2 := ⟨1, 1, 1⟩

  let sideAB := join A B
  let sideCD := join C D
  let sideAC := join A C
  let sideBD := join B D
  let sideAD := join A D
  let sideBC := join B C

  let P := meet sideAB sideCD
  let Q := meet sideAC sideBD
  let R := meet sideAD sideBC

  let diagLine : Line3 F2 := ⟨1, 1, 1⟩
  let P_on_diag := incidentBool P diagLine
  let Q_on_diag := incidentBool Q diagLine
  let R_on_diag := incidentBool R diagLine
  let collinear := collinearBool P Q R

  IO.println s!"CHAR-001: P on x+y+z=0? {P_on_diag}"
  IO.println s!"CHAR-001: Q on x+y+z=0? {Q_on_diag}"
  IO.println s!"CHAR-001: R on x+y+z=0? {R_on_diag}"
  IO.println s!"CHAR-001: P, Q, R collinear? {collinear} (expected true)"
  if !collinear then
    throw <| IO.userError "CHAR-001 failed: diagonal points not collinear in Fano plane!"

  -- 3. DESCENT-001 Verification: Affine Descent and Parallelism
  let l1 : Line3 F2 := ⟨0, 1, 0⟩  -- y = 0
  let l2 : Line3 F2 := ⟨0, 1, 1⟩  -- y + z = 0 (Y = 1 in affine)
  let parallel := isParallel l1 l2
  let m := meet l1 l2
  IO.println s!"DESCENT-001: l1=[0:1:0] meets l2=[0:1:1] at {repr m}"
  IO.println s!"DESCENT-001: Are l1 and l2 parallel? {parallel} (expected true)"
  if !parallel then
    throw <| IO.userError "DESCENT-001 failed: parallel affine lines did not meet on z=0!"

  IO.println "All Realizations tests passed successfully!"
