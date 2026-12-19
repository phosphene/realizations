import Plausible
import Realizations
import UnitTests.Properties.Harness
import UnitTests.Properties.Generators

/-!
# UnitTests.Properties.GeometryProps (Tier 3 — Seam 2 Algorithmic-vs-Relational Cross-Checks)

Implements Seam 2 of the adapted AWS Cedar VGD paradigm (`docs/METHODOLOGY.md §3`):
randomized `Plausible` tests verifying that fast algebraic coordinate operations
(`join`, `meet`, `normalize`, `toAffine`, `isParallel`) agree with exhaustive relational
incidence semantics over `F2`, `F3`, and `F5`.
-/

namespace UnitTests.Properties

open Realizations
open Realizations.ProjectivePlane
open Realizations.AffineChart

private def scalePt {F : Type} [ComputableField F] (s : F) (p : Point3 F) : Point3 F :=
  ⟨s * p.x, s * p.y, s * p.z⟩

private def normalizeLine {F : Type} [ComputableField F] (l : Line3 F) : Option (Line3 F) :=
  (normalize ⟨l.a, l.b, l.c⟩).map fun p => ⟨p.x, p.y, p.z⟩

/-- Seam 2 relational oracle: brute-force unique line incident with distinct `p` and `q`. -/
private def relationalJoin {F : Type} [ComputableField F] (p q : Point3 F) : Option (Line3 F) :=
  match (allLines F).filter (fun l => incidentBool p l && incidentBool q l) with
  | [l] => some l
  | _   => none

/-- Seam 2 relational oracle: brute-force unique point incident with distinct `l` and `m`. -/
private def relationalMeet {F : Type} [ComputableField F] (l m : Line3 F) : Option (Point3 F) :=
  match (allPoints F).filter (fun p => incidentBool p l && incidentBool p m) with
  | [p] => some p
  | _   => none

/-- Runs all Tier 3 `Plausible` positive property suites across `F2`, `F3`, and `F5`. -/
def runGeometryPropertyTests : IO Unit := do
  -- 1. Scaling invariance of bilinear incidence over F5
  assertPlausible "F5 incidence scaling invariance"
    (∀ (s : F5) (p : Point3 F5) (l : Line3 F5),
      s ≠ 0 → incidentBool (scalePt s p) l = incidentBool p l)

  -- 2. Seam 2 cross-check: algebraic cross-product `join` agrees with relational filter over F3 & F5
  assertPlausible "P²(F3) algebraic join == relational join"
    (∀ (p q : SamplePoint F3),
      p ≠ q → normalizeLine (join p.val q.val) = relationalJoin p.val q.val)
  assertPlausible "P²(F5) algebraic join == relational join"
    (∀ (p q : SamplePoint F5),
      p ≠ q → normalizeLine (join p.val q.val) = relationalJoin p.val q.val)

  -- 3. Seam 2 cross-check: algebraic cross-product `meet` agrees with relational filter over F3 & F5
  assertPlausible "P²(F3) algebraic meet == relational meet"
    (∀ (l m : SampleLine F3),
      l ≠ m → normalize (meet l.val m.val) = relationalMeet l.val m.val)
  assertPlausible "P²(F5) algebraic meet == relational meet"
    (∀ (l m : SampleLine F5),
      l ≠ m → normalize (meet l.val m.val) = relationalMeet l.val m.val)

  -- 4. Incidence of join/meet outputs
  assertPlausible "P²(F5) join incident with both inputs"
    (∀ (p q : Point3 F5),
      incidentBool p (join p q) = true ∧ incidentBool q (join p q) = true)
  assertPlausible "P²(F5) meet incident with both inputs"
    (∀ (l m : Line3 F5),
      incidentBool (meet l m) l = true ∧ incidentBool (meet l m) m = true)

  -- 5. Collinearity & concurrence permutation symmetry over F5
  assertPlausible "P²(F5) collinearBool permutation symmetry"
    (∀ (p q r : Point3 F5),
      collinearBool p q r = collinearBool q p r ∧
      collinearBool p q r = collinearBool p r q)
  assertPlausible "P²(F5) concurrentBool permutation symmetry"
    (∀ (l m n : Line3 F5),
      concurrentBool l m n = concurrentBool m l n ∧
      concurrentBool l m n = concurrentBool l n m)

  -- 6. Affine chart round-trip and parallelism characterization over F5 (unconditional, 0 discards)
  assertPlausible "A²(F5) toAffine ∘ toProjective = some"
    (∀ (a : AffinePoint F5), toAffine (toProjective a) = some a)
  assertPlausible "A²(F5) parallelism symmetry"
    (∀ (l m : SampleAffineLine F5), isParallel l.val m.val = isParallel m.val l.val)
  assertPlausible "A²(F5) parallel iff shared ideal point on H_∞"
    (∀ (l m : SampleAffineLine F5),
      isParallel l.val m.val =
        (normalize (meet l.val (lineAtInfinity (F := F5))) ==
         normalize (meet m.val (lineAtInfinity (F := F5)))))

end UnitTests.Properties
