module

public import Verify.Challenge
import Proofs.Duality
import Proofs.Polarity
import Proofs.DesarguesDual
import Proofs.AffineDescent
import Proofs.F2ProjectivePlane
import Proofs.F3ProjectivePlane
import Proofs.CounterModels
import Proofs.Characteristics
import Proofs.Coordinatization
import Proofs.IdealConic
import Proofs.RationalPlane
import Proofs.Moulton.NonDesargues

public section

/-!
# Verify.Solution

Reference proof entrypoint discharging every frozen synthetic, soundness, independence,
coordinatization, ideal-element, and touchstone contract in `Verify.Challenge`.
All `Proofs.*` dependencies are private `import`s—the public interface exposes only the
frozen contract boundary (`Verify.Challenge`).
-/

namespace Verify.Solution

open Verify.Challenge

theorem syntheticDualitySolution : SyntheticDualityContract :=
  fun _ hI => Proofs.Duality.dual_isProjectivePlane hI

theorem syntheticPlayfairSolution : SyntheticPlayfairContract :=
  fun _ hI d l p hNot =>
    Proofs.AffineDescent.playfair_unique_parallel hI d l p hNot

theorem dualDesarguesSolution : DualDesarguesInvolutiveContract :=
  fun I => Proofs.DesarguesDual.dualDesargues_involutive I

theorem f2ProjectivePlaneSolution : F2ProjectivePlaneContract :=
  Proofs.F2ProjectivePlane.f2_isProjectivePlane

theorem f3ProjectivePlaneSolution : F3ProjectivePlaneContract :=
  Proofs.F3ProjectivePlane.f3_isProjectivePlane

theorem f5ProjectivePlaneSolution : F5ProjectivePlaneContract :=
  Proofs.F3ProjectivePlane.f5_isProjectivePlane

theorem rawPointCoordinatesObstructionSolution : RawPointCoordinatesObstructionContract :=
  Proofs.CounterModels.rawPointCoordinatesF2_not_projectivePlane

theorem fanoIndependenceSolution : FanoIndependenceContract :=
  ⟨Proofs.F2ProjectivePlane.f2_isProjectivePlane,
   Proofs.F3ProjectivePlane.f3_isProjectivePlane,
   Proofs.Characteristics.fano_axiom_false_f2,
   Proofs.Characteristics.fano_axiom_true_f3⟩

theorem desarguesUniversalSolution : DesarguesUniversalContract :=
  ⟨Proofs.Coordinatization.desargues_f3,
   Proofs.Coordinatization.desargues_f5⟩

theorem pappusUniversalSolution : PappusUniversalContract :=
  ⟨Proofs.Coordinatization.pappus_f3,
   Proofs.Coordinatization.pappus_f5⟩

theorem pappusF3WitnessSolution : PappusF3WitnessContract :=
  Proofs.Coordinatization.pappus_f3_witness

theorem conicIdealTrichotomySolution : ConicIdealTrichotomyContract := by
  rcases Proofs.IdealConic.conic_ideal_trichotomy_f5 with
    ⟨h1, h2, h3, h4, h5, h6, _, _, h9, h10⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h9, h10⟩

theorem syntheticPolarityTangentSolution : SyntheticPolarityTangentContract :=
  fun _ hI π _ hp => Proofs.Polarity.polar_isTangentLine hI π hp

theorem vonStaudtConicBifurcationSolution : VonStaudtConicBifurcationContract :=
  Proofs.IdealConic.vonStaudt_conic_bifurcation

theorem rationalPlaneUniversalSolution : RationalPlaneUniversalContract :=
  ⟨Proofs.RationalPlane.rationalIncidence_isProjectivePlane,
   Proofs.RationalPlane.rationalIncidence_fano,
   Proofs.RationalPlane.rationalIncidence_desargues,
   Proofs.RationalPlane.rationalIncidence_pappus,
   Proofs.RationalPlane.rationalIncidence_unitConicOval⟩

theorem desarguesIndependenceSolution : DesarguesIndependenceContract :=
  ⟨Proofs.RationalPlane.rationalIncidence_isProjectivePlane,
   Proofs.Moulton.moultonIncidence_isProjectivePlane,
   Proofs.RationalPlane.rationalIncidence_desargues,
   Proofs.Moulton.moultonIncidence_not_desargues⟩

theorem fanoCardinalitySolution : fanoCardinalityChallenge = true := by
  decide

theorem affineParallelismSolution : affineParallelismChallenge = true := by
  decide

end Verify.Solution
