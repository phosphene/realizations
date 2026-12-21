module

public import Theory.Incidence
public import Proofs.Projective.Exterior
public import Proofs.Projective.CanonicalProps
import Proofs.Algebra.FieldLemmas
import Proofs.Projective.Syzygy
import Proofs.Projective.Collinear
import Proofs.Projective.Plane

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
  rcases exists_canonical_of_ne_zero hv with ⟨u, s, hs, hEq⟩
  have hu1 : (homogeneousIncidence F).incident u l₁ :=
    (incidentBool_eq_true_iff _ _).mpr
      ((mul_eq_zero (by rw [← incidencePairing_scale, ← hEq]; exact h1)).resolve_left hs)
  have hu2 : (homogeneousIncidence F).incident u l₂ :=
    (incidentBool_eq_true_iff _ _).mpr
      ((mul_eq_zero (by rw [← incidencePairing_scale, ← hEq]; exact h2)).resolve_left hs)
  rcases homogeneousIncidence_isProjectivePlane.unique_meet l₁ l₂ hlne with ⟨_, _, hUniq⟩
  exact ⟨s, hs, ((hUniq u ⟨hu1, hu2⟩).trans (hUniq x ⟨hx1, hx2⟩).symm) ▸ hEq⟩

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
  have hP := homogeneousIncidence_isProjectivePlane (F := F)
  if hab : a = b then
    subst hab
    if hac : a = c then
      subst hac
      if hx : a.val.x = 0 then
        let alt : HomogeneousPoint F := ⟨⟨1, 0, 0⟩, by simp [isCanonicalPoint]⟩
        have hne : a ≠ alt := fun h => LawfulField.one_ne_zero ((congrArg (·.val.x) h).symm.trans hx)
        rcases hP.unique_join a alt hne with ⟨l, ⟨ha, _⟩, _⟩
        exact ⟨l, ha, ha, ha⟩
      else
        let alt : HomogeneousPoint F := ⟨⟨0, 1, 0⟩, by simp [isCanonicalPoint]⟩
        have hne : a ≠ alt := fun h => hx (congrArg (·.val.x) h)
        rcases hP.unique_join a alt hne with ⟨l, ⟨ha, _⟩, _⟩
        exact ⟨l, ha, ha, ha⟩
    else
      rcases hP.unique_join a c hac with ⟨l, ⟨ha, hc⟩, _⟩
      exact ⟨l, ha, ha, hc⟩
  else
    have hjne : dualLine (join a.val b.val) ≠ ⟨0, 0, 0⟩ := fun h =>
      join_ne_zero_of_ne hab (LineCoordinates.ext (congrArg PointCoordinates.x h)
        (congrArg PointCoordinates.y h) (congrArg PointCoordinates.z h))
    rcases exists_canonical_of_ne_zero hjne with ⟨lp, s, hs, hEq⟩
    let l : HomogeneousLine F := dualHomogeneousPoint lp
    have hToInc : ∀ p : PointCoordinates F, incidencePairing p (join a.val b.val) = 0 →
        incidentBool p l.val = true := fun p hp => by
      have hjEq : join a.val b.val = dualPoint (scalePoint lp.val s) :=
        LineCoordinates.ext (congrArg PointCoordinates.x hEq)
          (congrArg PointCoordinates.y hEq) (congrArg PointCoordinates.z hEq)
      rw [hjEq, incidencePairing_scale_dual p lp.val s] at hp
      exact (incidentBool_eq_true_iff p l.val).mpr ((mul_eq_zero hp).resolve_left hs)
    exact ⟨l, hToInc a.val (exteriorBracket_self13 a.val b.val),
              hToInc b.val (exteriorBracket_self23 b.val a.val), hToInc c.val hZero⟩

end Proofs.Projective
