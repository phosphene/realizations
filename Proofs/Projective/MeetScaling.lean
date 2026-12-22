module

public import Theory.Incidence
public import Proofs.Projective.Exterior
public import Proofs.Projective.CanonicalProps
import Proofs.Algebra.FieldLemmas
import Proofs.Projective.Syzygy
import Proofs.Projective.Collinear

public section

/-!
# Proofs.Projective.MeetScaling (Layer 3 — Incidence Meet Scaling & Bracket Criterion)

Thin sibling of `Proofs.Projective.Plane` providing shared scaling/incidence lemmas and
the constructive `exteriorBracket = 0 ↔ collinear` bridge used privately by Fano,
Desargues, and Pappus.
-/

namespace Proofs.Projective

open Realizations Realizations.ProjectivePlane Theory.Incidence
open Proofs.Algebra Proofs.Algebra.LawfulField Proofs.Canonical

variable {F : Type} [ComputableField F] [LawfulField F]

theorem scale_diag_of_meet {v : PointCoordinates F} {x : HomogeneousPoint F}
    {l₁ l₂ : HomogeneousLine F} (hv : v ≠ ⟨0, 0, 0⟩) (hlne : l₁ ≠ l₂)
    (h1 : incidencePairing v l₁.val = 0) (h2 : incidencePairing v l₂.val = 0)
    (hx1 : (homogeneousIncidence F).incident x l₁)
    (hx2 : (homogeneousIncidence F).incident x l₂) :
    ∃ s : F, s ≠ 0 ∧ v = scalePoint x.val s := by
  obtain ⟨u, s, hs, hEq⟩ := exists_canonical_of_ne_zero hv
  have hu1 : Incident u l₁ :=
    (mul_eq_zero (by rw [← incidencePairing_scale, ← hEq]; exact h1)).resolve_left hs
  have hu2 : Incident u l₂ :=
    (mul_eq_zero (by rw [← incidencePairing_scale, ← hEq]; exact h2)).resolve_left hs
  obtain ⟨_, _, hUniq⟩ := unique_meet_incident l₁ l₂ hlne
  have hux : u = x :=
    (hUniq u ⟨hu1, hu2⟩).trans
      (hUniq x ⟨(incidentBool_eq_true_iff_incident x l₁).mp hx1,
                (incidentBool_eq_true_iff_incident x l₂).mp hx2⟩).symm
  exact ⟨s, hs, hux ▸ hEq⟩

theorem pairing_comb_zero {α β : F} {u v : HomogeneousPoint F} {l : HomogeneousLine F}
    (hu : (homogeneousIncidence F).incident u l) (hv : (homogeneousIncidence F).incident v l) :
    incidencePairing (addPoints (scalePoint u.val α) (scalePoint v.val β)) l.val = 0 := by
  rw [incidencePairing_add, incidencePairing_scale, incidencePairing_scale,
      (incidentBool_eq_true_iff _ _).mp hu, (incidentBool_eq_true_iff _ _).mp hv,
      mul_zero, mul_zero, LawfulField.add_zero]

theorem pairing_sub_zero {α β : F} {u v : HomogeneousPoint F} {l : HomogeneousLine F}
    (hu : (homogeneousIncidence F).incident u l) (hv : (homogeneousIncidence F).incident v l) :
    incidencePairing (subtractPoints (scalePoint u.val α) (scalePoint v.val β)) l.val = 0 := by
  rw [incidencePairing_subtract, incidencePairing_scale, incidencePairing_scale,
      (incidentBool_eq_true_iff _ _).mp hu, (incidentBool_eq_true_iff _ _).mp hv,
      mul_zero, mul_zero, sub_self]

theorem sub_scale_ne_zero {α β : F} {u v : HomogeneousPoint F}
    (hα : α ≠ 0) (hβ : β ≠ 0) (huv : u ≠ v) :
    subtractPoints (scalePoint u.val α) (scalePoint v.val β) ≠ ⟨0, 0, 0⟩ := fun h => by
  have hEq : scalePoint v.val β = scalePoint u.val α := by
    apply PointCoordinates.ext <;>
      first
      | exact (eq_of_sub_eq_zero (congrArg PointCoordinates.x h)).symm
      | exact (eq_of_sub_eq_zero (congrArg PointCoordinates.y h)).symm
      | exact (eq_of_sub_eq_zero (congrArg PointCoordinates.z h)).symm
  have hScaled : v.val = scalePoint u.val (ComputableField.inv β * α) := by
    have h1 := congrArg (scalePoint · (ComputableField.inv β)) hEq
    rwa [scalePoint_scalePoint, scalePoint_scalePoint, inv_mul_cancel hβ, scalePoint_one] at h1
  exact huv (canonical_eq_of_scale (mul_ne_zero (inv_ne_zero hβ) hα) hScaled)

/-- Constructive converse: vanishing `exteriorBracket` implies collinearity (even if `a = b`). -/
theorem collinear_of_exteriorBracket_eq_zero {a b c : HomogeneousPoint F}
    (hZero : exteriorBracket a.val b.val c.val = 0) :
    (homogeneousIncidence F).collinear a b c := by
  if hab : a = b then
    subst hab
    if hac : a = c then
      subst hac
      if hx : a.val.x = 0 then
        let alt : HomogeneousPoint F := ⟨⟨1, 0, 0⟩, by simp [isCanonicalPoint]⟩
        have hne : a ≠ alt := HomogeneousPoint.ne_of_x_ne (by rw [hx]; exact LawfulField.one_ne_zero.symm)
        have ha := (incidentBool_eq_true_iff_incident _ _).mpr (left_incident_joinLine a alt hne)
        exact ⟨joinLine a alt hne, ha, ha, ha⟩
      else
        let alt : HomogeneousPoint F := ⟨⟨0, 1, 0⟩, by simp [isCanonicalPoint]⟩
        have hne : a ≠ alt := HomogeneousPoint.ne_of_x_ne hx
        have ha := (incidentBool_eq_true_iff_incident _ _).mpr (left_incident_joinLine a alt hne)
        exact ⟨joinLine a alt hne, ha, ha, ha⟩
    else
      exact ⟨joinLine a c hac,
        (incidentBool_eq_true_iff_incident _ _).mpr (left_incident_joinLine a c hac),
        (incidentBool_eq_true_iff_incident _ _).mpr (left_incident_joinLine a c hac),
        (incidentBool_eq_true_iff_incident _ _).mpr (right_incident_joinLine a c hac)⟩
  else
    exact ⟨joinLine a b hab,
      (incidentBool_eq_true_iff_incident _ _).mpr (left_incident_joinLine a b hab),
      (incidentBool_eq_true_iff_incident _ _).mpr (right_incident_joinLine a b hab),
      (incidentBool_eq_true_iff_incident _ _).mpr
        ((incident_canonicalLine_iff (join_ne_zero_of_ne hab)).mpr hZero)⟩

end Proofs.Projective
