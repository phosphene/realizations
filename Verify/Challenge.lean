module

public import Theory.Incidence
public import Theory.Hierarchy
public import Theory.Configurations
public import Theory.Desargues
public import Theory.Pappus
public import Theory.Polarity
public import Spec
public import Realizations.FiniteFields
public import Realizations.ProjectivePlane
public import Realizations.FinitePlane
public import Realizations.Canonical
public import Realizations.AffineChart
public import Realizations.Conic
public import Realizations.Rational
public import Realizations.Moulton

@[expose] public section

/-!
# Verify.Challenge (Frozen Public Contract Boundary — Bundled Option B)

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
open Realizations.Moulton
open Theory.Incidence
open Theory.Hierarchy
open Theory.Configurations
open Theory.Desargues
open Theory.Pappus
open Theory.Polarity

/-- Extrinsic canonical point subtype stated directly from `Realizations.Canonical`. -/
abbrev HomogeneousPoint (F : Type) [ComputableField F] : Type :=
  { p : PointCoordinates F // isCanonicalPoint p = true }

/-- Extrinsic canonical line subtype stated directly from `Realizations.Canonical`. -/
abbrev HomogeneousLine (F : Type) [ComputableField F] : Type :=
  { l : LineCoordinates F // isCanonicalLine l = true }

/-- Plain-data incidence structure for ℙ²(F) stated directly from `Realizations.Canonical`. -/
abbrev homogeneousIncidence (F : Type) [ComputableField F] : IncidenceStructure where
  Point := HomogeneousPoint F
  Line := HomogeneousLine F
  incident p l := incidentBool p.val l.val = true

/-- Plain-data incidence structure on raw unnormalized coordinate triples (counter-model carrier). -/
abbrev rawCoordinatesIncidence (F : Type) [ComputableField F] : IncidenceStructure where
  Point := PointCoordinates F
  Line := LineCoordinates F
  incident p l := incidentBool p l = true

/-- Extrinsic canonical point of ℙ²(ℚ): canonical projective triple of reduced rationals. -/
abbrev RationalHomogeneousPoint : Type :=
  { p : PointCoordinates Rational //
      isCanonicalPoint p = true ∧
      Rational.isReduced p.x = true ∧
      Rational.isReduced p.y = true ∧
      Rational.isReduced p.z = true }

/-- Extrinsic canonical line of ℙ²(ℚ): canonical projective triple of reduced rationals. -/
abbrev RationalHomogeneousLine : Type :=
  { l : LineCoordinates Rational //
      isCanonicalLine l = true ∧
      Rational.isReduced l.a = true ∧
      Rational.isReduced l.b = true ∧
      Rational.isReduced l.c = true }

/-- Plain-data incidence structure for the infinite rational projective plane ℙ²(ℚ). -/
abbrev rationalIncidence : IncidenceStructure where
  Point := RationalHomogeneousPoint
  Line := RationalHomogeneousLine
  incident p l := incidentBool p.val l.val = true

/-- Extrinsic reduced Moulton point carrier (zero quotienting). -/
abbrev MoultonPointReduced : Type :=
  { p : MoultonPoint // MoultonPoint.isReduced p = true }

/-- Extrinsic reduced Moulton line carrier (zero quotienting). -/
abbrev MoultonLineReduced : Type :=
  { l : MoultonLine // MoultonLine.isReduced l = true }

/-- Plain-data incidence structure for the Rational Moulton Plane `ℳ(ℚ)`. -/
abbrev moultonIncidence : IncidenceStructure where
  Point := MoultonPointReduced
  Line := MoultonLineReduced
  incident p l := moultonIncidentBool p.val l.val = true

/-! ## Purely Synthetic Contracts (`Theory/` Only) -/

/-- Contract 1 (Synthetic Duality): Every projective plane `I` induces a dual projective plane `I.dual`. -/
def SyntheticDualityContract : Prop :=
  ∀ I : IncidenceStructure, IsProjectivePlane I → IsProjectivePlane I.dual

/-- Contract 2 (Synthetic Playfair): Every affine descent of any projective plane satisfies
    Playfair's unique-parallel postulate. -/
def SyntheticPlayfairContract : Prop :=
  ∀ (I : IncidenceStructure), IsProjectivePlane I →
    ∀ (d : AffineDescent I) (l : d.AffineLine) (p : d.AffinePoint),
      ¬ d.affineIncident p l →
      ExistsUnique (fun m : d.AffineLine => d.affineIncident p m ∧ d.parallel l m)

/-- Contract 3 (Synthetic Desargues Duality): Double-dualizing Desargues recovers Desargues. -/
def DualDesarguesInvolutiveContract : Prop :=
  ∀ I : IncidenceStructure, DualDesarguesAxiom I.dual ↔ DesarguesAxiom I

/-! ## Anti-Vacuity Realization Soundness, Independence & Ledger Contracts -/

/-- Contract 4: ℙ²(𝔽₂) satisfies `IsProjectivePlane` under exact bilinear incidence. -/
def F2ProjectivePlaneContract : Prop :=
  IsProjectivePlane (homogeneousIncidence F2)

/-- Contract 5: ℙ²(𝔽₃) satisfies `IsProjectivePlane` under exact bilinear incidence. -/
def F3ProjectivePlaneContract : Prop :=
  IsProjectivePlane (homogeneousIncidence F3)

/-- Contract 6: ℙ²(𝔽₅) satisfies `IsProjectivePlane` under exact bilinear incidence. -/
def F5ProjectivePlaneContract : Prop :=
  IsProjectivePlane (homogeneousIncidence F5)

/-- Contract 7 (Sharpness): Raw unnormalized `PointCoordinates F2` cannot satisfy `IsProjectivePlane`. -/
def RawPointCoordinatesObstructionContract : Prop :=
  ¬ IsProjectivePlane (rawCoordinatesIncidence F2)

/-- Contract 8 (Two-Sided Syntactic Independence): Fano's axiom fails in ℙ²(𝔽₂) and holds
    universally in ℙ²(𝔽₃) under exact bilinear incidence. -/
def FanoIndependenceContract : Prop :=
  IsProjectivePlane (homogeneousIncidence F2) ∧
  IsProjectivePlane (homogeneousIncidence F3) ∧
  ¬ FanoAxiom (homogeneousIncidence F2) ∧
    FanoAxiom (homogeneousIncidence F3)

/-- Contract 9 (Universal Desargues): Desargues's theorem holds universally in ℙ²(𝔽₃) and ℙ²(𝔽₅). -/
def DesarguesUniversalContract : Prop :=
  DesarguesAxiom (homogeneousIncidence F3) ∧
  DesarguesAxiom (homogeneousIncidence F5)

/-- Contract 10 (Universal Pappus): Pappus's theorem holds universally in ℙ²(𝔽₃) and ℙ²(𝔽₅). -/
def PappusUniversalContract : Prop :=
  PappusAxiom (homogeneousIncidence F3) ∧
  PappusAxiom (homogeneousIncidence F5)

/-- Contract 11 (`COORD-001`): Certified Pappus hexagon witness exists in ℙ²(𝔽₃). -/
def PappusF3WitnessContract : Prop :=
  ∃ (l m : HomogeneousLine F3) (a₁ a₂ a₃ b₁ b₂ b₃ p q r : HomogeneousPoint F3),
    IsPappusConfig (homogeneousIncidence F3) l m a₁ a₂ a₃ b₁ b₂ b₃ ∧
    IsPappusCrossTriple (homogeneousIncidence F3) a₁ a₂ a₃ b₁ b₂ b₃ p q r ∧
    (homogeneousIncidence F3).collinear p q r

/-- Contract 12 (`IDEAL-001`): Unit conic `x² + y² - z² = 0` in ℙ²(𝔽₅) has two ideal circular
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

/-- Contract 13 (Synthetic Von Staudt Tangent): In every projective plane with any polarity `π`,
    the polar of an absolute point `p` is a synthetic tangent meeting no other absolute point. -/
def SyntheticPolarityTangentContract : Prop :=
  ∀ (I : IncidenceStructure), IsProjectivePlane I →
    ∀ (π : Polarity I) (p : I.Point),
      π.isAbsolutePoint p → π.IsTangentLine (π.polar p)

/-- Contract 14 (Von Staudt Conic Bifurcation): `unitConicBool` is realized as a synthetic
    polarity on ℙ²(𝔽₂) and ℙ²(𝔽₅), failing `IsOvalConic` in 𝔽₂ and satisfying it in 𝔽₅. -/
def VonStaudtConicBifurcationContract : Prop :=
  ∃ (π2 : Polarity (homogeneousIncidence F2)) (π5 : Polarity (homogeneousIncidence F5)),
    (∀ p, π2.isAbsolutePoint p ↔ unitConicBool p.val = true) ∧
    (∀ p, π5.isAbsolutePoint p ↔ unitConicBool p.val = true) ∧
    ¬ π2.IsOvalConic ∧ π5.IsOvalConic

/-- Contract 15 (Infinite Rational Plane ℙ²(ℚ)): The infinite rational projective plane
    satisfies `IsProjectivePlane`, `FanoAxiom`, `DesarguesAxiom`, `PappusAxiom`, and
    realizes `unitConicBool` as a von Staudt oval polarity (`IsOvalConic`). -/
def RationalPlaneUniversalContract : Prop :=
  IsProjectivePlane rationalIncidence ∧
  FanoAxiom rationalIncidence ∧
  DesarguesAxiom rationalIncidence ∧
  PappusAxiom rationalIncidence ∧
  ∃ π : Polarity rationalIncidence,
    (∀ p, π.isAbsolutePoint p ↔ unitConicBool p.val = true) ∧ π.IsOvalConic

/-- Contract 16 (Two-Sided Syntactic Independence of Desargues): Both ℙ²(ℚ) and the
    Rational Moulton Plane `ℳ(ℚ)` satisfy `IsProjectivePlane`, while `DesarguesAxiom`
    holds universally in ℙ²(ℚ) and fails in `ℳ(ℚ)`. -/
def DesarguesIndependenceContract : Prop :=
  IsProjectivePlane rationalIncidence ∧
  IsProjectivePlane moultonIncidence ∧
  DesarguesAxiom rationalIncidence ∧
  ¬ DesarguesAxiom moultonIncidence

/-! ## Executable Touchstone Contracts -/

/-- Contract 17: The Fano Plane ℙ²(𝔽₂) has exactly 7 canonical points and 7 canonical lines. -/
def fanoCardinalityChallenge : Bool :=
  (allPoints F2).length == 7 && (allLines F2).length == 7

/-- Contract 18: In ℙ²(𝔽₂), `[0:1:0]` and `[0:1:1]` are parallel in the affine chart `H_∞ : z = 0`. -/
def affineParallelismChallenge : Bool :=
  AffineChart.isParallel (⟨0, 1, 0⟩ : LineCoordinates F2) (⟨0, 1, 1⟩ : LineCoordinates F2)

end Verify.Challenge
