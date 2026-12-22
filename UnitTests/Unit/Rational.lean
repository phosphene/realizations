import Realizations

/-!
# UnitTests.Unit.Rational (Tier 2 — Exact `Rational` & Infinite ℙ²(ℚ) Unit Oracles)

Compile-time `#guard` assertions and runtime unit tests exercising:
1. Plain-data `Rational` exact arithmetic, sign normalization, GCD reduction, and ordering.
2. Infinite-plane ℙ²(ℚ) join/meet, affine chart round-trips, and Pythagorean rational
   points on the von Staudt unit conic `x² + y² = z²` (`[3:4:5]`, `[5:12:13]`, `[8:15:17]`).
-/

namespace UnitTests.Unit.Rational

open Realizations
open Realizations.Rational
open Realizations.ProjectivePlane
open Realizations.AffineChart
open Realizations.Conic

private def mkQ (n : Int) (d : Nat) : Realizations.Rational :=
  Rational.mkNormalized n d

-- Tier 2 compile-time `#guard` checks on `Rational`
#guard mkQ 1 2 + mkQ 1 3 == mkQ 5 6
#guard mkQ 2 3 * mkQ 3 4 == mkQ 1 2
#guard mkQ (-2) 6 == mkQ (-1) 3
#guard ComputableField.inv (0 : Realizations.Rational) == 0
#guard ComputableField.inv (mkQ (-3) 5) == mkQ (-5) 3
#guard Rational.isReduced (mkQ 6 9) == true
#guard Rational.isReduced ⟨2, 4⟩ == false
#guard Rational.isReduced ⟨1, 0⟩ == false
#guard Rational.ltBool (mkQ (-1) 2) (mkQ 1 3) == true
#guard Rational.leBool (mkQ 2 3) (mkQ 4 6) == true

-- Pythagorean unit-conic points in ℙ²(ℚ) normalized to canonical representatives
#guard normalize (⟨mkQ 3 1, mkQ 4 1, mkQ 5 1⟩ : PointCoordinates Realizations.Rational) ==
  some ⟨1, mkQ 4 3, mkQ 5 3⟩
#guard unitConicBool (⟨1, mkQ 4 3, mkQ 5 3⟩ : PointCoordinates Realizations.Rational) == true
#guard unitConicBool (⟨1, mkQ 12 5, mkQ 13 5⟩ : PointCoordinates Realizations.Rational) == true
#guard unitConicBool (⟨1, mkQ 15 8, mkQ 17 8⟩ : PointCoordinates Realizations.Rational) == true

/-- Runs all Tier 2 exact `Rational` and ℙ²(ℚ) unit checks. -/
def runRationalUnitTests : IO Unit := do
  -- 1. Arithmetic & normalization checks
  if !(mkQ 7 12 - mkQ 1 4 == mkQ 1 3) then
    throw <| IO.userError "[UNIT FAIL] Rational subtraction 7/12 - 1/4 != 1/3"
  if !(mkQ (-6) 15 / mkQ 9 10 == mkQ (-4) 9) then
    throw <| IO.userError "[UNIT FAIL] Rational division (-6/15) / (9/10) != -4/9"

  -- 2. Pythagorean rational points on unit conic + von Staudt polar/tangent checks
  let conicPts : List (PointCoordinates Realizations.Rational) :=
    [ ⟨1, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, mkQ 4 3, mkQ 5 3⟩,
      ⟨1, mkQ 12 5, mkQ 13 5⟩, ⟨1, mkQ 15 8, mkQ 17 8⟩ ]
  for p in conicPts do
    if !isCanonicalPoint p then
      throw <| IO.userError s!"[UNIT FAIL] Conic point not canonical: {repr p}"
    if !unitConicBool p then
      throw <| IO.userError s!"[UNIT FAIL] Conic point fails unitConicBool: {repr p}"
    let pol := unitPolarLine p
    if !incidentBool p pol then
      throw <| IO.userError s!"[UNIT FAIL] Conic point not self-conjugate under unitPolarLine: {repr p}"
    if unitPolePoint pol != p then
      throw <| IO.userError s!"[UNIT FAIL] unitPolePoint (unitPolarLine p) != p for {repr p}"
    for q in conicPts do
      if q != p && incidentBool q pol then
        throw <| IO.userError s!"[UNIT FAIL] Tangent at {repr p} met distinct conic point {repr q}"

  -- 3. Affine chart round-trip and join/meet in ℙ²(ℚ)
  let a : AffinePoint Realizations.Rational := ⟨mkQ 2 3, mkQ (-5) 7⟩
  if toAffine (toProjective a) != some a then
    throw <| IO.userError "[UNIT FAIL] Affine chart round-trip failed on (2/3, -5/7)"
  let p1 : PointCoordinates Realizations.Rational := ⟨1, mkQ 2 3, mkQ (-5) 7⟩
  let p2 : PointCoordinates Realizations.Rational := ⟨1, mkQ (-1) 4, mkQ 3 2⟩
  match canonicalJoin p1 p2 with
  | none => throw <| IO.userError "[UNIT FAIL] canonicalJoin failed on distinct rational points"
  | some l =>
    if !isCanonicalLine l || !incidentBool p1 l || !incidentBool p2 l then
      throw <| IO.userError "[UNIT FAIL] canonicalJoin in ℙ²(ℚ) failed incidence/canonicality"

  IO.println "  ✔ Tier 2 Rational & ℙ²(ℚ) Unit Oracles: PASSED (exact arithmetic, Pythagorean conics, von Staudt tangents, affine chart)."

end UnitTests.Unit.Rational
