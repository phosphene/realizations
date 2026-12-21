import Plausible
import Spec
import Realizations
import UnitTests.Properties.Harness
import UnitTests.Properties.Generators
import UnitTests.Unit.SpecAndCanonical

/-!
# UnitTests.Properties.IncidenceProps (Tier 3 — AWS Cedar Differential Cross-Checks: Incidence)

Randomized `Plausible` tests verifying scaling invariance and the AWS Cedar differential
seam (`Realizations == Spec`) for projective join, meet, collinearity, and concurrency
across `F3` and `F5`.
-/

namespace UnitTests.Properties

open Spec
open Realizations
open Realizations.ProjectivePlane
open UnitTests.Unit.SpecAndCanonical

private def scalePt {F : Type} [ComputableField F] (s : F) (p : PointCoordinates F) : PointCoordinates F :=
  ⟨s * p.x, s * p.y, s * p.z⟩

/-- Runs Tier 3 `Plausible` differential cross-checks for projective incidence, join, and meet. -/
def runIncidencePropertyTests : IO Unit := do
  let specF3 := mkRealizationSpec F3
  let specF5 := mkRealizationSpec F5

  -- 1. Scaling invariance of bilinear incidence over F5
  assertPlausible "F5 incidence scaling invariance"
    (∀ (s : F5) (p : PointCoordinates F5) (l : LineCoordinates F5),
      s ≠ 0 → incidentBool (scalePt s p) l = incidentBool p l)

  -- 2. Cedar Differential Seam: `Realizations.canonicalJoin == Spec.join` (unconditional!)
  assertPlausible "P²(F3) Realizations.canonicalJoin == Spec.join"
    (∀ (p q : SamplePoint F3),
      canonicalJoin p.val q.val = specF3.join p.val q.val)
  assertPlausible "P²(F5) Realizations.canonicalJoin == Spec.join"
    (∀ (p q : SamplePoint F5),
      canonicalJoin p.val q.val = specF5.join p.val q.val)

  -- 3. Cedar Differential Seam: `Realizations.canonicalMeet == Spec.meet` (unconditional!)
  assertPlausible "P²(F3) Realizations.canonicalMeet == Spec.meet"
    (∀ (l m : SampleLine F3),
      canonicalMeet l.val m.val = specF3.meet l.val m.val)
  assertPlausible "P²(F5) Realizations.canonicalMeet == Spec.meet"
    (∀ (l m : SampleLine F5),
      canonicalMeet l.val m.val = specF5.meet l.val m.val)

  -- 4. Cedar Differential Seam: `collinearBool == Spec.collinear` & `concurrentBool == Spec.concurrent`
  assertPlausible "P²(F5) Realizations.collinearBool == Spec.collinear"
    (∀ (p q r : SamplePoint F5),
      collinearBool p.val q.val r.val = specF5.collinear p.val q.val r.val)
  assertPlausible "P²(F5) Realizations.concurrentBool == Spec.concurrent"
    (∀ (l m n : SampleLine F5),
      concurrentBool l.val m.val n.val = specF5.concurrent l.val m.val n.val)

end UnitTests.Properties
