import Verify.Challenge
import Proofs.F2ProjectivePlane
import Proofs.F3ProjectivePlane
import Proofs.CounterModels

/-!
# Verify.Solution

Reference proof entrypoint discharging every frozen contract in `Verify.Challenge`
using Layer 3 theorems from `Proofs/`, audited by `Verify.AxiomAudit`.
-/

namespace Verify.Solution

open Verify.Challenge

theorem f2ProjectivePlaneSolution : F2ProjectivePlaneContract :=
  ⟨Proofs.F2ProjectivePlane.instProjectivePlaneF2,
   Proofs.F2ProjectivePlane.f2_bilinear_incidence⟩

theorem f3ProjectivePlaneSolution : F3ProjectivePlaneContract :=
  ⟨Proofs.F3ProjectivePlane.instProjectivePlaneF3,
   Proofs.F3ProjectivePlane.f3_bilinear_incidence⟩

theorem rawPoint3ObstructionSolution : RawPoint3ObstructionContract :=
  Proofs.CounterModels.rawPoint3F2_not_projectivePlane

theorem fanoCardinalitySolution : fanoCardinalityChallenge = true := by
  decide

theorem affineParallelismSolution : affineParallelismChallenge = true := by
  decide

end Verify.Solution
