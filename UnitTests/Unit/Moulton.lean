import Realizations

/-!
# UnitTests.Unit.Moulton (Tier 2 — Exact Rational Moulton Plane `ℳ(ℚ)` Unit Oracles)

Compile-time `#guard` assertions and runtime unit tests exercising:
1. Bent (`m < 0, x > 0`) vs. unbent `moultonEval` refraction across `x = 0`.
2. Total computable `moultonJoin` and `moultonMeet` across affine, bent, parallel, vertical,
   and ideal cases.
3. The 7-point integer affine-translate non-Desarguesian witness (`q = (-4, 4) ∉ H_∞`).
-/

namespace UnitTests.Unit.Moulton

open Realizations Realizations.Rational Realizations.Moulton

private def q (n : Int) (d : Nat := 1) : Realizations.Rational :=
  Rational.mkNormalized n d

-- Refraction check: line `sloped (-1/2) 2` passes through `(-4, 4)`, `(0, 2)`, and bent `(1, 1)`
#guard moultonEval (q (-1) 2) 2 (q (-4)) == q 4
#guard moultonEval (q (-1) 2) 2 0 == q 2
#guard moultonEval (q (-1) 2) 2 1 == q 1
#guard moultonIncidentBool (.affine 1 1) (.sloped (q (-1) 2) 2) == true
#guard moultonIncidentBool (.affine (q (-4)) 4) (.sloped (q (-1)) 0) == true
#guard moultonIncidentBool (.affine (q (-4)) 4) (.sloped (q (-1) 2) 2) == true
#guard moultonIncidentBool (.affine (q (-4)) 4) .lineAtInfinity == false

-- Join/Meet round-trip on bent and parallel pairs
#guard moultonJoin (.affine 0 2) (.affine 1 1) == some (.sloped (q (-1) 2) 2)
#guard moultonMeet (.sloped (q (-1)) 0) (.sloped (q (-1) 2) 2) == some (.affine (q (-4)) 4)
#guard moultonMeet (.sloped 1 2) (.sloped 1 0) == some (.idealSlope 1)
#guard moultonMeet (.vertical (q (-2))) (.vertical 0) == some .idealVertical

/-- Runs all Tier 2 Rational Moulton Plane unit checks. -/
def runMoultonUnitTests : IO Unit := do
  -- 1. Bent join across x = 0: (-1, 3) to (1, 0) has psi(1) - psi(-1) = 2 - (-1) = 3, m = -1, b = 2
  let pL : MoultonPoint := .affine (q (-1)) 3
  let pR : MoultonPoint := .affine 1 0
  match moultonJoin pL pR with
  | none => throw <| IO.userError "[UNIT FAIL] moultonJoin returned none on distinct points (-1,3) and (1,0)"
  | some l =>
    if l != .sloped (q (-1)) 2 then
      throw <| IO.userError s!"[UNIT FAIL] Expected sloped (-1) 2 for (-1,3)-(1,0), got {repr l}"
    if !moultonIncidentBool pL l || !moultonIncidentBool pR l then
      throw <| IO.userError "[UNIT FAIL] Bent Moulton join failed incidence check"
    if !moultonIncidentBool (.affine 0 2) l then
      throw <| IO.userError "[UNIT FAIL] Bent Moulton join missed y-intercept (0, 2)"

  -- 2. Right-half-plane meet of two negative-slope lines
  let l1 : MoultonLine := .sloped (q (-1)) 4     -- y = -2x + 4 on x > 0
  let l2 : MoultonLine := .sloped (q (-1) 2) 3   -- y = -x + 3 on x > 0 -> meet at x = 1, y = 2
  match moultonMeet l1 l2 with
  | some p =>
    if p != .affine 1 2 || !moultonIncidentBool p l1 || !moultonIncidentBool p l2 then
      throw <| IO.userError s!"[UNIT FAIL] Expected right-half-plane meet (1,2), got {repr p}"
  | none => throw <| IO.userError "[UNIT FAIL] moultonMeet returned none on non-parallel bent lines"

  -- 3. Ideal & vertical join/meet checks
  if moultonJoin (.idealSlope 1) .idealVertical != some .lineAtInfinity then
    throw <| IO.userError "[UNIT FAIL] Join of distinct ideal points must be lineAtInfinity"
  if moultonMeet .lineAtInfinity (.vertical 3) != some .idealVertical then
    throw <| IO.userError "[UNIT FAIL] Meet of H_inf and vertical must be idealVertical"

  IO.println "  ✔ Tier 2 Rational Moulton Plane Unit Oracles: PASSED (refraction, bent join/meet, ideal completion)."

end UnitTests.Unit.Moulton
