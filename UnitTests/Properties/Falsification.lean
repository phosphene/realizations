import Plausible
import Realizations
import UnitTests.Properties.Harness
import UnitTests.Properties.Generators

/-!
# UnitTests.Properties.Falsification (Tier 3 — Active Counterexample Discovery)

Phosphene DFT signature: asserts that `Plausible` genuinely discovers concrete
counterexamples to false strengthenings, confirming non-vacuity and sharpness of our
synthetic axioms and algebraic models.
-/

namespace UnitTests.Properties

open Realizations
open Realizations.ProjectivePlane
open Realizations.AffineChart

private def isNonDegenerateQuad {F : Type} [ComputableField F]
    (a b c d : PointCoordinates F) : Bool :=
  [a, b, c, d].eraseDups.length == 4 &&
  !collinearBool a b c && !collinearBool a b d &&
  !collinearBool a c d && !collinearBool b c d

private def diagonalsNonCollinear {F : Type} [ComputableField F]
    (a b c d : PointCoordinates F) : Bool :=
  let p := meet (join a b) (join c d)
  let q := meet (join a c) (join b d)
  let r := meet (join a d) (join b c)
  !collinearBool p q r

/-- Runs all Tier 3 negative / counterexample falsification tests. -/
def runFalsificationTests : IO Unit := do
  -- 1. Raw PointCoordinates includes the zero triple ⟨0,0,0⟩ (motivates canonical carrier in Milestone 2)
  assertFalsified "Raw PointCoordinates F2 contains zero triple"
    (∀ p : PointCoordinates F2, isNonZero p = true)

  -- 2. Distinct raw PointCoordinates F3 triples can normalize to the same projective point (scaling!)
  assertFalsified "Raw PointCoordinates F3 distinct triples can represent the same projective point"
    (∀ p q : PointCoordinates F3,
      isNonZero p = true → isNonZero q = true → p ≠ q → normalize p ≠ normalize q)

  -- 3. Fano's axiom FAILS in P²(F2) (CHAR-001 syntactic independence witness)
  assertFalsified "Fano non-collinearity fails in P²(F2)"
    (∀ (a b c d : SamplePoint F2),
      isNonDegenerateQuad a.val b.val c.val d.val = true →
      diagonalsNonCollinear a.val b.val c.val d.val = true)
    (numInst := 200)

  -- 4. Parallel affine lines in A²(F3) do NOT meet at an ordinary affine point (z ≠ 0)
  assertFalsified "Distinct affine lines in A²(F3) need not meet in the affine chart"
    (∀ (l m : SampleAffineLine F3),
      l ≠ m → (toAffine (meet l.val m.val)).isSome = true)

  -- 5. Ideal points on H_∞ in P²(F5) do NOT descend to A²(F5)
  assertFalsified "Points in P²(F5) need not descend to A²(F5)"
    (∀ (p : SamplePoint F5), (toAffine p.val).isSome = true)

  -- 6. Canonical join is undefined (`none`) when inputs coincide (`p = q`)
  assertFalsified "canonicalJoin p q is not always some (fails on p = q)"
    (∀ (p q : SamplePoint F3), (canonicalJoin p.val q.val).isSome = true)

  -- 7. Von Staudt unit conic fails `IsOvalConic` in characteristic 2 (`P²(F2)` has 3 collinear absolute points)
  assertFalsified "Unit conic oval condition fails in P²(F2) (3 collinear absolute points exist)"
    (∀ (a b c : SamplePoint F2),
      ((a.val != b.val) && (a.val != c.val) && (b.val != c.val) &&
       Conic.unitConicBool a.val && Conic.unitConicBool b.val && Conic.unitConicBool c.val) = true →
      collinearBool a.val b.val c.val = false)
    (numInst := 400)

  -- 8. Raw `Rational` fails `isReduced` (motivates extrinsic `ReducedRational` subtype)
  assertFalsified "Raw Rational admits unreduced/zero-denominator records"
    (∀ (n : Int) (d : Nat), Rational.isReduced ⟨n, d⟩ = true)

  -- 9. Raw `Rational` distinct records can share identical cross-products (`2/4` vs `1/2`)
  assertFalsified "Raw Rational equality does not coincide with fraction equivalence"
    (∀ (n : Int) (d : Nat),
      (d > 0) → (⟨2 * n, 2 * d⟩ : Realizations.Rational) = ⟨n, d⟩)

  -- 10. Bent Moulton lines violate Euclidean collinearity across `x = 0`
  assertFalsified "Three points on a Moulton sloped line need not be Euclidean-collinear"
    (∀ (m b : Int),
      let mr := Rational.ofInt m
      let br := Rational.ofInt b
      let yL := Moulton.moultonEval mr br (Rational.ofInt (-1))
      let y0 := Moulton.moultonEval mr br 0
      let yR := Moulton.moultonEval mr br 1
      -- Euclidean collinearity on x = -1, 0, 1 requires yL + yR == 2 * y0
      (yL + yR == (2 : Realizations.Rational) * y0) = true)

end UnitTests.Properties
