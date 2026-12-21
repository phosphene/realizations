import Plausible
import Spec
import Realizations
import UnitTests.Properties.Harness
import UnitTests.Properties.Generators
import UnitTests.Unit.SpecAndCanonical

/-!
# UnitTests.Properties.AffineAndFanoProps (Tier 3 — Affine Descent, Duality & Fano Checks)

Randomized `Plausible` tests verifying the AWS Cedar differential seam for affine
parallelism (`isParallel == Spec.parallel`), projective join/meet/duality invariants,
affine chart round-trips, and Fano's axiom on odd-characteristic planes `P²(F3)` & `P²(F5)`.
-/

namespace UnitTests.Properties

open Spec
open Realizations
open Realizations.ProjectivePlane
open Realizations.AffineChart
open UnitTests.Unit.SpecAndCanonical

/-- Runs Tier 3 `Plausible` differential cross-checks for affine descent, duality, and Fano. -/
def runAffineAndFanoPropertyTests : IO Unit := do
  let specF3 := mkRealizationSpec F3
  let specF5 := mkRealizationSpec F5
  let affF5  := mkRealizationAffineSpec F5

  -- 1. Cedar Differential Seam: `AffineChart.isParallel == Spec.FiniteAffineDescent.parallel`
  assertPlausible "A²(F5) Realizations.isParallel == Spec.parallel"
    (∀ (l m : SampleAffineLine F5),
      isParallel l.val m.val = affF5.parallel l.val m.val)

  -- 2. Incidence & duality invariants over F5
  assertPlausible "P²(F5) join incident with both inputs"
    (∀ (p q : PointCoordinates F5),
      incidentBool p (join p q) = true ∧ incidentBool q (join p q) = true)
  assertPlausible "P²(F5) meet incident with both inputs"
    (∀ (l m : LineCoordinates F5),
      incidentBool (meet l m) l = true ∧ incidentBool (meet l m) m = true)
  assertPlausible "P²(F5) coordinate duality preserves Spec incidence"
    (∀ (p : SamplePoint F5) (l : SampleLine F5),
      specF5.inc p.val l.val = specF5.dual.inc l.val p.val)
  assertPlausible "A²(F5) toAffine ∘ toProjective = some"
    (∀ (a : AffinePoint F5), toAffine (toProjective a) = some a)

  -- 3. Randomized Fano verification over odd-characteristic planes P²(F3) and P²(F5)
  assertPlausible "P²(F3) Fano's axiom holds on random complete quadrangles"
    (∀ (a b c d : SamplePoint F3),
      specF3.checkFrame a.val b.val c.val d.val = true →
      specF3.checkFanoQuad a.val b.val c.val d.val = true)
  assertPlausible "P²(F5) Fano's axiom holds on random complete quadrangles"
    (∀ (a b c d : SamplePoint F5),
      specF5.checkFrame a.val b.val c.val d.val = true →
      specF5.checkFanoQuad a.val b.val c.val d.val = true)

end UnitTests.Properties
