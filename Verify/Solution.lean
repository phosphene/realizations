import Verify.Challenge
import Proofs.Duality
import Proofs.DesarguesDual
import Proofs.AffineDescent
import Proofs.F2ProjectivePlane
import Proofs.F3ProjectivePlane
import Proofs.CounterModels
import Proofs.Characteristics
import Proofs.Coordinatization
import Proofs.IdealConic

/-!
# Verify.Solution

Reference proof entrypoint discharging every frozen synthetic, soundness, independence,
coordinatization, ideal-element, and touchstone contract in `Verify.Challenge`.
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

theorem dualDesarguesSolution : DualDesarguesInvolutiveContract :=
  fun Point Line _ => Proofs.DesarguesDual.dualDesargues_involutive Point Line

theorem f2ProjectivePlaneSolution : F2ProjectivePlaneContract :=
  ⟨Proofs.F2ProjectivePlane.instProjectivePlaneF2,
   Proofs.F2ProjectivePlane.f2_bilinear_incidence⟩

theorem f3ProjectivePlaneSolution : F3ProjectivePlaneContract :=
  ⟨Proofs.F3ProjectivePlane.instProjectivePlaneF3,
   Proofs.F3ProjectivePlane.f3_bilinear_incidence⟩

theorem f5ProjectivePlaneSolution : F5ProjectivePlaneContract :=
  ⟨Proofs.F3ProjectivePlane.instProjectivePlaneF5,
   Proofs.F3ProjectivePlane.f5_bilinear_incidence⟩

theorem rawPointCoordinatesObstructionSolution : RawPointCoordinatesObstructionContract :=
  Proofs.CounterModels.rawPointCoordinatesF2_not_projectivePlane

theorem fanoIndependenceSolution : FanoIndependenceContract :=
  ⟨Proofs.F2ProjectivePlane.instProjectivePlaneF2,
   Proofs.F3ProjectivePlane.instProjectivePlaneF3,
   Proofs.F2ProjectivePlane.f2_bilinear_incidence,
   Proofs.F3ProjectivePlane.f3_bilinear_incidence,
   Proofs.Characteristics.fano_axiom_false_f2,
   Proofs.Characteristics.fano_axiom_true_f3⟩

theorem desarguesUniversalSolution : DesarguesUniversalContract :=
  ⟨Proofs.F3ProjectivePlane.instProjectivePlaneF3,
   Proofs.F3ProjectivePlane.instProjectivePlaneF5,
   Proofs.F3ProjectivePlane.f3_bilinear_incidence,
   Proofs.F3ProjectivePlane.f5_bilinear_incidence,
   Proofs.Coordinatization.desargues_f3,
   Proofs.Coordinatization.desargues_f5⟩

theorem pappusUniversalSolution : PappusUniversalContract :=
  ⟨Proofs.F3ProjectivePlane.instProjectivePlaneF3,
   Proofs.F3ProjectivePlane.instProjectivePlaneF5,
   Proofs.F3ProjectivePlane.f3_bilinear_incidence,
   Proofs.F3ProjectivePlane.f5_bilinear_incidence,
   Proofs.Coordinatization.pappus_f3,
   Proofs.Coordinatization.pappus_f5⟩

theorem pappusF3WitnessSolution : PappusF3WitnessContract :=
  ⟨Proofs.F3ProjectivePlane.instProjectivePlaneF3,
   Proofs.F3ProjectivePlane.f3_bilinear_incidence,
   ⟨⟨0, 1, 0⟩, by decide⟩, ⟨⟨1, 0, 0⟩, by decide⟩,
   ⟨⟨1, 0, 0⟩, by decide⟩, ⟨⟨1, 0, 1⟩, by decide⟩, ⟨⟨1, 0, 2⟩, by decide⟩,
   ⟨⟨0, 1, 0⟩, by decide⟩, ⟨⟨0, 1, 1⟩, by decide⟩, ⟨⟨0, 1, 2⟩, by decide⟩,
   ⟨⟨1, 1, 1⟩, by decide⟩, ⟨⟨1, 1, 2⟩, by decide⟩, ⟨⟨1, 1, 0⟩, by decide⟩,
   Proofs.Coordinatization.pappus_f3_witness⟩

theorem conicIdealTrichotomySolution : ConicIdealTrichotomyContract := by
  rcases Proofs.IdealConic.conic_ideal_trichotomy_f5 with
    ⟨h1, h2, h3, h4, h5, h6, _, _, h9, h10⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h9, h10⟩

theorem fanoCardinalitySolution : fanoCardinalityChallenge = true := by
  decide

theorem affineParallelismSolution : affineParallelismChallenge = true := by
  decide

end Verify.Solution
