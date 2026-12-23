module

public import Theory.Incidence
public import Proofs.Projective.Exterior
public import Proofs.Projective.CanonicalProps
import Proofs.Algebra.FieldLemmas
import Proofs.Projective.Contraction
import Proofs.Projective.Syzygy

public section

/-!
# Proofs.Projective.Collinear (Layer 3 — Constructive Join/Meet Uniqueness & Collinearity)

Declarative projective domain theorems (`unique_join_incident`, `unique_meet_incident`)
and thin `incidentBool` corollaries (`unique_join_field`, `unique_meet_field`), plus
exterior-bracket collinearity criteria constructively over any `[LawfulField F]`
(zero `Classical.choice`).
-/

namespace Proofs.Projective

open Realizations
open Realizations.ProjectivePlane
open Theory.Incidence
open Proofs.Algebra
open Proofs.Algebra.LawfulField
open Proofs.Canonical

variable {F : Type} [ComputableField F] [LawfulField F]

/-- **Declarative Unique Join:** Any two distinct projective points determine a unique line. -/
theorem unique_join_incident (p q : HomogeneousPoint F) (hpq : p ≠ q) :
    ExistsUnique (fun l : HomogeneousLine F => Incident p l ∧ Incident q l) := by
  refine ⟨joinLine p q hpq,
    ⟨left_incident_joinLine p q hpq, right_incident_joinLine p q hpq⟩, ?_⟩
  rintro m ⟨hpm, hqm⟩
  -- Any line incident with p and q contracts with (join p q) to zero
  apply eq_canonicalLine_of_meet_eq_zero
  simp [grassmann_contraction, hpm.eq_zero, hqm.eq_zero]

/-- Thin executable corollary for `homogeneousIncidence` / `incidentBool` callers. -/
theorem unique_join_field (p q : HomogeneousPoint F) (hpq : p ≠ q) :
    ExistsUnique (fun l : HomogeneousLine F =>
      incidentBool p.val l.val = true ∧ incidentBool q.val l.val = true) := by
  simpa only [incidentBool_eq_true_iff_incident] using unique_join_incident p q hpq

/-- **Declarative Unique Meet:** Any two distinct projective lines determine a unique point. -/
theorem unique_meet_incident (l m : HomogeneousLine F) (hlm : l ≠ m) :
    ExistsUnique (fun p : HomogeneousPoint F => Incident p l ∧ Incident p m) := by
  refine ⟨meetPoint l m hlm,
    ⟨left_incident_meetPoint l m hlm, right_incident_meetPoint l m hlm⟩, ?_⟩
  rintro q ⟨hql, hqm⟩
  -- Dualizing q gives a line through dual(l) and dual(m), contracting with their join to zero
  apply eq_dualHomogeneousLine_of_dual_eq
  apply eq_canonicalLine_of_meet_eq_zero
  simp [grassmann_contraction, ((incident_dual_iff q l).mpr hql).eq_zero,
        ((incident_dual_iff q m).mpr hqm).eq_zero]

/-- Thin executable corollary for `homogeneousIncidence` / `incidentBool` callers. -/
theorem unique_meet_field (l m : HomogeneousLine F) (hlm : l ≠ m) :
    ExistsUnique (fun p : HomogeneousPoint F =>
      incidentBool p.val l.val = true ∧ incidentBool p.val m.val = true) := by
  simpa only [incidentBool_eq_true_iff_incident] using unique_meet_incident l m hlm

theorem exteriorBracket_eq_zero_of_incident {a b c : HomogeneousPoint F} {l : HomogeneousLine F}
    (ha : incidentBool a.val l.val = true) (hb : incidentBool b.val l.val = true)
    (hc : incidentBool c.val l.val = true) :
    exteriorBracket a.val b.val c.val = 0 := by
  if hab : a = b then simp [hab]
  else
    have hEq : l = joinLine a b hab := by
      apply eq_canonicalLine_of_meet_eq_zero
      simp [grassmann_contraction, ((incidentBool_eq_true_iff_incident a l).mp ha).eq_zero,
            ((incidentBool_eq_true_iff_incident b l).mp hb).eq_zero]
    have hc' : Incident c (joinLine a b hab) :=
      hEq ▸ (incidentBool_eq_true_iff_incident c l).mp hc
    exact (incident_canonicalLine_iff (join_ne_zero_of_ne hab)).mp hc'

theorem not_collinear_of_exteriorBracket_ne_zero {a b c : HomogeneousPoint F}
    (hDet : exteriorBracket a.val b.val c.val ≠ 0) :
    ¬ (homogeneousIncidence F).collinear a b c :=
  fun ⟨_, ha, hb, hc⟩ => hDet (exteriorBracket_eq_zero_of_incident ha hb hc)

theorem exteriorBracket_ne_zero_of_not_collinear {a b c : HomogeneousPoint F} (hab : a ≠ b)
    (hNot : ¬ (homogeneousIncidence F).collinear a b c) :
    exteriorBracket a.val b.val c.val ≠ 0 := fun hZero =>
  hNot ⟨joinLine a b hab,
    (incidentBool_eq_true_iff_incident _ _).mpr (left_incident_joinLine a b hab),
    (incidentBool_eq_true_iff_incident _ _).mpr (right_incident_joinLine a b hab),
    (incidentBool_eq_true_iff_incident _ _).mpr
      ((incident_canonicalLine_iff (join_ne_zero_of_ne hab)).mpr hZero)⟩

end Proofs.Projective
