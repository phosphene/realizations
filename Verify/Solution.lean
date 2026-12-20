import Verify.Challenge
import Proofs.Duality
import Proofs.AffineDescent
import Proofs.F2ProjectivePlane
import Proofs.F3ProjectivePlane
import Proofs.CounterModels
import Proofs.Characteristics

/-!
# Verify.Solution

Reference proof entrypoint discharging every frozen synthetic, soundness, independence,
and touchstone contract in `Verify.Challenge` using Layer 3 theorems from `Proofs/`.
-/

namespace Verify.Solution

open Verify.Challenge

theorem syntheticDualitySolution : SyntheticDualityContract :=
  fun Point Line _ =>
    ⟨Proofs.Duality.dualProjectivePlane Point Line,
     Proofs.Duality.dualProjectivePlane_incident Point Line⟩

theorem syntheticPlayfairSolution : SyntheticPlayfairContract :=
  fun _ _ _ d l p hNot =>
    Proofs.AffineDescent.playfair_unique_parallel d l p hNot

theorem f2ProjectivePlaneSolution : F2ProjectivePlaneContract :=
  ⟨Proofs.F2ProjectivePlane.instProjectivePlaneF2,
   Proofs.F2ProjectivePlane.f2_bilinear_incidence⟩

theorem f3ProjectivePlaneSolution : F3ProjectivePlaneContract :=
  ⟨Proofs.F3ProjectivePlane.instProjectivePlaneF3,
   Proofs.F3ProjectivePlane.f3_bilinear_incidence⟩

theorem rawPoint3ObstructionSolution : RawPoint3ObstructionContract :=
  Proofs.CounterModels.rawPoint3F2_not_projectivePlane

theorem fanoIndependenceSolution : FanoIndependenceContract :=
  ⟨Proofs.F2ProjectivePlane.instProjectivePlaneF2,
   Proofs.F3ProjectivePlane.instProjectivePlaneF3,
   Proofs.F2ProjectivePlane.f2_bilinear_incidence,
   Proofs.F3ProjectivePlane.f3_bilinear_incidence,
   Proofs.Characteristics.fano_axiom_false_f2,
   Proofs.Characteristics.fano_axiom_true_f3⟩

theorem fanoCardinalitySolution : fanoCardinalityChallenge = true := by
  decide

theorem affineParallelismSolution : affineParallelismChallenge = true := by
  decide

end Verify.Solution
