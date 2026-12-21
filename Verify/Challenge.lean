import Theory.Incidence
import Theory.Hierarchy
import Theory.Configurations
import Theory.Desargues
import Theory.Pappus
import Spec
import Realizations.FiniteFields
import Realizations.ProjectivePlane
import Realizations.Canonical
import Realizations.AffineChart
import Realizations.Conic

/-!
# Verify.Challenge (Frozen Public Contract Boundary — Option B)

Imports strictly `Theory/`, `Spec/`, and `Realizations/` (zero `Proofs/` imports).
Freezes synthetic contracts, realization soundness & independence contracts,
coordinatization/ideal-element contracts, and executable touchstone contracts.
-/

namespace Verify.Challenge

open Spec.FiniteIncidence
open Realizations
open Realizations.ProjectivePlane
open Realizations.AffineChart
open Realizations.Conic
open Theory.Incidence
open Theory.Hierarchy
open Theory.Configurations
open Theory.Desargues
open Theory.Pappus

/-- Extrinsic canonical point subtype stated directly from `Realizations.Canonical`. -/
abbrev HomogeneousPoint (F : Type) [ComputableField F] : Type :=
  { p : PointCoordinates F // isCanonicalPoint p = true }

/-- Extrinsic canonical line subtype stated directly from `Realizations.Canonical`. -/
abbrev HomogeneousLine (F : Type) [ComputableField F] : Type :=
  { l : LineCoordinates F // isCanonicalLine l = true }

/-! ## Purely Synthetic Contracts (`Theory/` Only) -/

/-- Contract 1 (Synthetic Duality): Every `ProjectivePlane Point Line` induces a dual
    `ProjectivePlane Line Point` with exact transposed incidence. -/
def SyntheticDualityContract : Prop :=
  ∀ (Point Line : Type) [pp : ProjectivePlane Point Line],
    ∃ dp : ProjectivePlane Line Point, ∀ l p, dp.incident l p ↔ pp.incident p l

/-- Contract 2 (Synthetic Playfair): Every affine descent of any `ProjectivePlane` satisfies
    Playfair's unique-parallel postulate. -/
def SyntheticPlayfairContract : Prop :=
  ∀ (Point Line : Type) [ProjectivePlane Point Line] (d : AffineDescent Point Line)
    (l : d.AffineLine) (p : d.AffinePoint),
    ¬ d.affineIncident p l →
    ExistsUnique (fun m : d.AffineLine => d.affineIncident p m ∧ d.parallel l m)

/-- Contract 3 (Synthetic Desargues Duality): Double-dualizing Desargues recovers Desargues. -/
def DualDesarguesInvolutiveContract : Prop :=
  ∀ (Point Line : Type) [pp : ProjectivePlane Point Line],
    @DualDesarguesAxiom Line Point ⟨fun l p => pp.incident p l⟩ ↔ DesarguesAxiom Point Line

/-! ## Anti-Vacuity Realization Soundness, Independence & Ledger Contracts -/

/-- Contract 4: ℙ²(𝔽₂) forms a `ProjectivePlane` under exact bilinear incidence. -/
def F2ProjectivePlaneContract : Prop :=
  ∃ pp : ProjectivePlane (HomogeneousPoint F2) (HomogeneousLine F2),
    ∀ p l, pp.incident p l ↔ incidentBool p.val l.val = true

/-- Contract 5: ℙ²(𝔽₃) forms a `ProjectivePlane` under exact bilinear incidence. -/
def F3ProjectivePlaneContract : Prop :=
  ∃ pp : ProjectivePlane (HomogeneousPoint F3) (HomogeneousLine F3),
    ∀ p l, pp.incident p l ↔ incidentBool p.val l.val = true

/-- Contract 6: ℙ²(𝔽₅) forms a `ProjectivePlane` under exact bilinear incidence. -/
def F5ProjectivePlaneContract : Prop :=
  ∃ pp : ProjectivePlane (HomogeneousPoint F5) (HomogeneousLine F5),
    ∀ p l, pp.incident p l ↔ incidentBool p.val l.val = true

/-- Contract 7 (Sharpness): Raw unnormalized `PointCoordinates F2` cannot satisfy `ProjectivePlane`. -/
def RawPointCoordinatesObstructionContract : Prop :=
  ¬ ∃ pp : ProjectivePlane (PointCoordinates F2) (LineCoordinates F2),
    ∀ p l, pp.incident p l ↔ incidentBool p l = true

/-- Contract 8 (Two-Sided Syntactic Independence): Fano's axiom fails in ℙ²(𝔽₂) and holds
    universally in ℙ²(𝔽₃) under exact bilinear incidence. -/
def FanoIndependenceContract : Prop :=
  ∃ (pp2 : ProjectivePlane (HomogeneousPoint F2) (HomogeneousLine F2))
    (pp3 : ProjectivePlane (HomogeneousPoint F3) (HomogeneousLine F3)),
    (∀ p l, pp2.incident p l ↔ incidentBool p.val l.val = true) ∧
    (∀ p l, pp3.incident p l ↔ incidentBool p.val l.val = true) ∧
    ¬ @FanoAxiom _ _ pp2.toIncidenceStructure ∧
      @FanoAxiom _ _ pp3.toIncidenceStructure

/-- Contract 9 (Universal Desargues): Desargues's theorem holds universally in ℙ²(𝔽₃) and ℙ²(𝔽₅). -/
def DesarguesUniversalContract : Prop :=
  ∃ (pp3 : ProjectivePlane (HomogeneousPoint F3) (HomogeneousLine F3))
    (pp5 : ProjectivePlane (HomogeneousPoint F5) (HomogeneousLine F5)),
    (∀ p l, pp3.incident p l ↔ incidentBool p.val l.val = true) ∧
    (∀ p l, pp5.incident p l ↔ incidentBool p.val l.val = true) ∧
    @DesarguesAxiom _ _ pp3.toIncidenceStructure ∧
    @DesarguesAxiom _ _ pp5.toIncidenceStructure

/-- Contract 10 (Universal Pappus): Pappus's theorem holds universally in ℙ²(𝔽₃) and ℙ²(𝔽₅). -/
def PappusUniversalContract : Prop :=
  ∃ (pp3 : ProjectivePlane (HomogeneousPoint F3) (HomogeneousLine F3))
    (pp5 : ProjectivePlane (HomogeneousPoint F5) (HomogeneousLine F5)),
    (∀ p l, pp3.incident p l ↔ incidentBool p.val l.val = true) ∧
    (∀ p l, pp5.incident p l ↔ incidentBool p.val l.val = true) ∧
    @PappusAxiom _ _ pp3.toIncidenceStructure ∧
    @PappusAxiom _ _ pp5.toIncidenceStructure

/-- Contract 11 (`COORD-001`): Certified Pappus hexagon witness exists in ℙ²(𝔽₃). -/
def PappusF3WitnessContract : Prop :=
  ∃ (pp3 : ProjectivePlane (HomogeneousPoint F3) (HomogeneousLine F3)),
    (∀ p l, pp3.incident p l ↔ incidentBool p.val l.val = true) ∧
    ∃ (l m : HomogeneousLine F3) (a₁ a₂ a₃ b₁ b₂ b₃ p q r : HomogeneousPoint F3),
      @IsPappusConfig _ _ pp3.toIncidenceStructure l m a₁ a₂ a₃ b₁ b₂ b₃ ∧
      @IsPappusCrossTriple _ _ pp3.toIncidenceStructure a₁ a₂ a₃ b₁ b₂ b₃ p q r ∧
      @collinear _ _ pp3.toIncidenceStructure p q r

/-- Contract 9 (`IDEAL-001`): Unit conic `x² + y² - z² = 0` in ℙ²(𝔽₅) has two ideal circular
    points `[1:2:0]`, `[1:3:0]` on `H_∞` and partitions all 31 lines into 6/15/10. -/
def ConicIdealTrichotomyContract : Prop :=
  let S : Spec.FiniteIncidence (PointCoordinates F5) (LineCoordinates F5) := ⟨allPoints F5, allLines F5, incidentBool⟩
  circularPointPosF5 ≠ circularPointNegF5 ∧
  unitConicBool circularPointPosF5 = true ∧
  unitConicBool circularPointNegF5 = true ∧
  isAtInfinity circularPointPosF5 = true ∧
  isAtInfinity circularPointNegF5 = true ∧
  S.classifyConicLine unitConicBool (lineAtInfinity (F := F5)) = .secant ∧
  (unitConicPoints F5).length = 6 ∧
  S.conicLineCounts unitConicBool = (10, 6, 15)

/-! ## Executable Touchstone Contracts -/

/-- Contract 10: The Fano Plane ℙ²(𝔽₂) has exactly 7 canonical points and 7 canonical lines. -/
def fanoCardinalityChallenge : Bool :=
  (allPoints F2).length == 7 && (allLines F2).length == 7

/-- Contract 11: In ℙ²(𝔽₂), `[0:1:0]` and `[0:1:1]` are parallel in the affine chart `H_∞ : z = 0`. -/
def affineParallelismChallenge : Bool :=
  AffineChart.isParallel (⟨0, 1, 0⟩ : LineCoordinates F2) (⟨0, 1, 1⟩ : LineCoordinates F2)

end Verify.Challenge
