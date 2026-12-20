import Plausible
import Spec
import Realizations
import UnitTests.Properties.Harness
import UnitTests.Properties.Generators
import UnitTests.Unit.SpecAndCanonical

/-!
# UnitTests.Properties.GeometryProps (Tier 3 — AWS Cedar Differential Cross-Checks: `Realizations == Spec`)

Directly implements AWS Cedar's differential testing seam (`Eval_Realizations = Eval_Spec`):
randomized `Plausible` tests verifying that fast algebraic coordinate implementations in
`Realizations/` (`canonicalJoin`, `canonicalMeet`, `collinearBool`, `concurrentBool`,
`isParallel`) agree unconditionally with the sovereign coordinate-free reference semantics
in top-level `Spec/` (`Spec.join`, `Spec.meet`, `Spec.collinear`, `Spec.concurrent`, `Spec.parallel`).
-/

namespace UnitTests.Properties

open Spec
open Realizations
open Realizations.ProjectivePlane
open Realizations.AffineChart
open UnitTests.Unit.SpecAndCanonical

private def scalePt {F : Type} [ComputableField F] (s : F) (p : PointCoordinates F) : PointCoordinates F :=
  ⟨s * p.x, s * p.y, s * p.z⟩

/-- Runs all Tier 3 `Plausible` differential cross-checks (`Realizations == Spec`) across `F3` & `F5`. -/
def runGeometryPropertyTests : IO Unit := do
  let specF3 := mkRealizationSpec F3
  let specF5 := mkRealizationSpec F5
  let affF5  := mkRealizationAffineSpec F5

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

  -- 5. Cedar Differential Seam: `AffineChart.isParallel == Spec.FiniteAffineDescent.parallel`
  assertPlausible "A²(F5) Realizations.isParallel == Spec.parallel"
    (∀ (l m : SampleAffineLine F5),
      isParallel l.val m.val = affF5.parallel l.val m.val)

  -- 6. Incidence & duality invariants over F5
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

  -- 7. Randomized Fano verification over odd-characteristic planes P²(F3) and P²(F5)
  assertPlausible "P²(F3) Fano's axiom holds on random complete quadrangles"
    (∀ (a b c d : SamplePoint F3),
      specF3.checkFrame a.val b.val c.val d.val = true →
      specF3.checkFanoQuad a.val b.val c.val d.val = true)
  assertPlausible "P²(F5) Fano's axiom holds on random complete quadrangles"
    (∀ (a b c d : SamplePoint F5),
      specF5.checkFrame a.val b.val c.val d.val = true →
      specF5.checkFanoQuad a.val b.val c.val d.val = true)

end UnitTests.Properties
