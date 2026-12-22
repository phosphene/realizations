module

public import Theory.Incidence
public import Theory.Configurations
public import Theory.Desargues
public import Theory.Pappus
public import Theory.Polarity
public import Realizations.ProjectivePlane
public import Realizations.Canonical
public import Realizations.Conic
public import Realizations.Rational
import Proofs.Algebra.RationalCore
import Proofs.Algebra.Rational
import Proofs.Canonical
import Proofs.Polarity
import Proofs.CollineationTransfer
import Proofs.Projective.Plane
import Proofs.Projective.FanoChar
import Proofs.Projective.Desargues
import Proofs.Projective.Pappus
import Proofs.Projective.UnitPolarity
import Proofs.Projective.UnitConicOval

public section

/-!
# Proofs.RationalPlane (Layer 3 — Infinite Rational Projective Plane ℙ²(ℚ))

Crosses the finite-to-infinite model boundary without altering a single line of the
parametric geometry library (`Proofs/Projective/*`). Harvests all 5 universal theorems on
the infinite projective plane ℙ²(ℚ) constructively (`0 Classical.choice`, pure `Init`):
1. `IsProjectivePlane`
2. `FanoAxiom` (`char(ℚ) = 0 ≠ 2`)
3. `DesarguesAxiom`
4. `PappusAxiom`
5. Von Staudt `Polarity` realizing `unitConicBool` with `IsOvalConic`
and transports them via `rationalCollineation` onto the `Proofs`-free `rationalIncidence`
carrier exposed at the frozen `Verify/Challenge.lean` contract boundary.
-/

namespace Proofs.RationalPlane

open Realizations Realizations.ProjectivePlane Realizations.Conic
open Theory.Incidence Theory.Configurations Theory.Desargues Theory.Pappus Theory.Polarity
open Proofs.Algebra.Rational Proofs.Canonical Proofs.Polarity Proofs.CollineationTransfer Proofs.Projective

/-- Extrinsic canonical point of ℙ²(ℚ) stated directly over plain-data `Rational`. -/
abbrev RationalHomogeneousPoint : Type :=
  { p : PointCoordinates Rational //
      isCanonicalPoint p = true ∧ Rational.isReduced p.x = true ∧
      Rational.isReduced p.y = true ∧ Rational.isReduced p.z = true }

/-- Extrinsic canonical line of ℙ²(ℚ) stated directly over plain-data `Rational`. -/
abbrev RationalHomogeneousLine : Type :=
  { l : LineCoordinates Rational //
      isCanonicalLine l = true ∧ Rational.isReduced l.a = true ∧
      Rational.isReduced l.b = true ∧ Rational.isReduced l.c = true }

/-- Plain-data incidence structure for the infinite rational projective plane ℙ²(ℚ). -/
abbrev rationalIncidence : IncidenceStructure where
  Point := RationalHomogeneousPoint
  Line := RationalHomogeneousLine
  incident p l := incidentBool p.val l.val = true

private theorem beq_reduced_eq_val (a b : ReducedRational) :
    @BEq.beq ReducedRational instBEqOfDecidableEq a b = (a.val == b.val) :=
  Bool.eq_iff_iff.mpr
    (((Iff.of_eq decide_eq_true_eq).trans ⟨congrArg Subtype.val, Subtype.ext⟩).trans beq_iff_eq.symm)

private def forgetPoint (p : PointCoordinates ReducedRational) : PointCoordinates Rational :=
  ⟨p.x.val, p.y.val, p.z.val⟩

private def forgetLine (l : LineCoordinates ReducedRational) : LineCoordinates Rational :=
  ⟨l.a.val, l.b.val, l.c.val⟩

private theorem isCanonicalPoint_forget (p : PointCoordinates ReducedRational) :
    isCanonicalPoint (forgetPoint p) = isCanonicalPoint p := by
  unfold isCanonicalPoint forgetPoint
  rw [beq_reduced_eq_val p.x 1, beq_reduced_eq_val p.x 0, beq_reduced_eq_val p.y 1,
      beq_reduced_eq_val p.y 0, beq_reduced_eq_val p.z 1]; rfl

private theorem isCanonicalLine_forget (l : LineCoordinates ReducedRational) :
    isCanonicalLine (forgetLine l) = isCanonicalLine l := by
  unfold isCanonicalLine forgetLine
  rw [beq_reduced_eq_val l.a 1, beq_reduced_eq_val l.a 0, beq_reduced_eq_val l.b 1,
      beq_reduced_eq_val l.b 0, beq_reduced_eq_val l.c 1]; rfl

private theorem incidentBool_forget (p : PointCoordinates ReducedRational)
    (l : LineCoordinates ReducedRational) :
    incidentBool (forgetPoint p) (forgetLine l) = incidentBool p l :=
  (beq_reduced_eq_val (l.a * p.x + l.b * p.y + l.c * p.z) 0).symm

private theorem unitConicBool_forget (p : PointCoordinates ReducedRational) :
    unitConicBool (forgetPoint p) = unitConicBool p :=
  (beq_reduced_eq_val (p.x * p.x + p.y * p.y - p.z * p.z) 0).symm

/-- Canonical incidence collineation between `homogeneousIncidence ReducedRational` and
    the `Proofs`-free contract carrier `rationalIncidence`. -/
private def rationalCollineation :
    Collineation (homogeneousIncidence ReducedRational) rationalIncidence where
  toPoint p := ⟨forgetPoint p.val,
    (isCanonicalPoint_forget p.val).trans p.property,
    p.val.x.property, p.val.y.property, p.val.z.property⟩
  toLine l := ⟨forgetLine l.val,
    (isCanonicalLine_forget l.val).trans l.property,
    l.val.a.property, l.val.b.property, l.val.c.property⟩
  invPoint p :=
    let q : PointCoordinates ReducedRational :=
      ⟨⟨p.val.x, p.property.2.1⟩, ⟨p.val.y, p.property.2.2.1⟩, ⟨p.val.z, p.property.2.2.2⟩⟩
    ⟨q, (isCanonicalPoint_forget q).symm.trans p.property.1⟩
  invLine l :=
    let m : LineCoordinates ReducedRational :=
      ⟨⟨l.val.a, l.property.2.1⟩, ⟨l.val.b, l.property.2.2.1⟩, ⟨l.val.c, l.property.2.2.2⟩⟩
    ⟨m, (isCanonicalLine_forget m).symm.trans l.property.1⟩
  left_inv_point _ := rfl
  right_inv_point _ := rfl
  left_inv_line _ := rfl
  right_inv_line _ := rfl
  map_incident_iff p l := by
    change incidentBool (forgetPoint p.val) (forgetLine l.val) = true ↔ incidentBool p.val l.val = true
    rw [incidentBool_forget]

/-- **Universal Theorem 1:** Infinite ℙ²(ℚ) satisfies `IsProjectivePlane` (constructive). -/
theorem rationalIncidence_isProjectivePlane : IsProjectivePlane rationalIncidence :=
  collineation_isProjectivePlane rationalCollineation homogeneousIncidence_isProjectivePlane

/-- **Universal Theorem 2:** Infinite ℙ²(ℚ) satisfies `FanoAxiom` (`char(ℚ) = 0 ≠ 2`). -/
theorem rationalIncidence_fano : FanoAxiom rationalIncidence :=
  collineation_fano rationalCollineation (fano_of_characteristic_ne_two two_ne_zero_rat)

/-- **Universal Theorem 3:** Infinite ℙ²(ℚ) satisfies `DesarguesAxiom`. -/
theorem rationalIncidence_desargues : DesarguesAxiom rationalIncidence :=
  collineation_desargues rationalCollineation desargues_of_field

/-- **Universal Theorem 4:** Infinite ℙ²(ℚ) satisfies `PappusAxiom`. -/
theorem rationalIncidence_pappus : PappusAxiom rationalIncidence :=
  collineation_pappus rationalCollineation pappus_of_field

/-- **Universal Theorem 5:** Infinite ℙ²(ℚ) carries a von Staudt polarity realizing
    `unitConicBool` whose absolute points form an oval conic (`IsOvalConic`). -/
theorem rationalIncidence_unitConicOval :
    ∃ π : Polarity rationalIncidence,
      (∀ p, π.isAbsolutePoint p ↔ unitConicBool p.val = true) ∧ π.IsOvalConic := by
  let π := collineation_polarity rationalCollineation (unitPolarity ReducedRational)
  refine ⟨π, fun p => ?_,
    collineation_isOvalConic rationalCollineation (unitPolarity ReducedRational)
      (unitPolarity_isOvalConic two_ne_zero_rat)⟩
  rw [collineation_polarity_isAbsolutePoint_iff, unitPolarity_absolute_iff_unitConic]
  exact Iff.of_eq (congrArg (· = true) (unitConicBool_forget (rationalCollineation.invPoint p).val)).symm

end Proofs.RationalPlane
