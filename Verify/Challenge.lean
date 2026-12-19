import Theory.Incidence
import Theory.Hierarchy
import Realizations.FiniteFields
import Realizations.ProjectivePlane
import Realizations.AffineChart

/-!
# Verify.Challenge

Frozen public contract specification (Option B: freezes both synthetic `Theory` contracts
and concrete `Realizations` soundness contracts, while `Verify.Solution` discharges them
using `Proofs`).
-/

namespace Verify.Challenge

open Realizations
open Theory.Incidence

/-! ## Realization Soundness Contracts -/

/-- Public Contract 1:
Define an incidence structure on homogeneous coordinate triples over any computable field. -/
@[instance_reducible]
def incidenceStructureChallenge (F : Type) [ComputableField F] :
    IncidenceStructure (Point3 F) (Line3 F) :=
  { incident := fun p l => ProjectivePlane.incidentBool p l = true }

/-- Public Contract 2:
Verify that the Fano Plane P²(𝔽₂) has exactly 7 points and 7 lines. -/
def fanoCardinalityChallenge : Bool :=
  (ProjectivePlane.allPoints F2).length == 7 &&
  (ProjectivePlane.allLines F2).length == 7

/-- Public Contract 3:
Verify that in P²(𝔽₂), lines `[0:1:0]` and `[0:1:1]` are parallel in the affine chart `H_∞ : z = 0`. -/
def affineParallelismChallenge : Bool :=
  AffineChart.isParallel (⟨0, 1, 0⟩ : Line3 F2) (⟨0, 1, 1⟩ : Line3 F2)

end Verify.Challenge
