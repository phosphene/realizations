module

public import Theory.Incidence
public import Proofs.Projective.Exterior
public import Proofs.Projective.CanonicalProps
import Proofs.Algebra.FieldLemmas
import Proofs.Projective.Contraction
import Proofs.Projective.Syzygy

public section

/-!
# Proofs.Projective.Collinear (Layer 3 — Constructive Join Uniqueness & Collinearity Lemmas)

Establishes `unique_join_field` and `exteriorBracket_eq_zero_of_incident` constructively
over any `[LawfulField F]` via `grassmann_contraction` (zero `Classical.choice`).
-/

namespace Proofs.Projective

open Realizations
open Realizations.ProjectivePlane
open Theory.Incidence
open Proofs.Algebra
open Proofs.Algebra.LawfulField
open Proofs.Canonical

variable {F : Type} [ComputableField F] [LawfulField F]

theorem incidencePairing_scale_dual (p q : PointCoordinates F) (s : F) :
    incidencePairing p (dualPoint (scalePoint q s)) = s * incidencePairing p (dualPoint q) := by
  rw [← incidencePairing_dual p (dualPoint (scalePoint q s))]
  change incidencePairing (scalePoint q s) (dualPoint p) = _
  rw [incidencePairing_scale]
  exact congrArg (s * ·) (incidencePairing_dual p (dualPoint q))

theorem exteriorBracket_eq_zero_of_incident {a b c : HomogeneousPoint F} {l : HomogeneousLine F}
    (ha : incidentBool a.val l.val = true) (hb : incidentBool b.val l.val = true)
    (hc : incidentBool c.val l.val = true) :
    exteriorBracket a.val b.val c.val = 0 := by
  if hab : a = b then rw [hab, exteriorBracket_self12]
  else
    have hm0 : meet (join a.val b.val) l.val = ⟨0, 0, 0⟩ := by
      rw [grassmann_contraction, (incidentBool_eq_true_iff _ _).mp ha, (incidentBool_eq_true_iff _ _).mp hb]
      apply PointCoordinates.ext <;> unfold subtractPoints scalePoint <;> simp
    have hj0 : join (dualLine l.val) (dualLine (join a.val b.val)) = ⟨0, 0, 0⟩ := by
      have hSk := meet_skew (join a.val b.val) l.val; rw [hm0] at hSk
      have hm1 : meet l.val (join a.val b.val) = ⟨0, 0, 0⟩ := by
        apply PointCoordinates.ext <;>
          first
          | (have h := congrArg PointCoordinates.x hSk; unfold addPoints at h; simpa using h)
          | (have h := congrArg PointCoordinates.y hSk; unfold addPoints at h; simpa using h)
          | (have h := congrArg PointCoordinates.z hSk; unfold addPoints at h; simpa using h)
      exact LineCoordinates.ext (congrArg PointCoordinates.x hm1)
        (congrArg PointCoordinates.y hm1) (congrArg PointCoordinates.z hm1)
    rcases proportional_of_join_eq_zero (canonical_ne_zero (dualHomogeneousLine l)) hj0 with ⟨s, hs⟩
    have hjl : join a.val b.val = dualPoint (scalePoint (dualLine l.val) s) :=
      LineCoordinates.ext (congrArg PointCoordinates.x hs)
        (congrArg PointCoordinates.y hs) (congrArg PointCoordinates.z hs)
    unfold exteriorBracket
    rw [hjl, incidencePairing_scale_dual,
        show dualPoint (dualLine l.val) = l.val from rfl,
        (incidentBool_eq_true_iff _ _).mp hc, mul_zero]

theorem exteriorBracket_ne_zero_of_not_collinear {a b c : HomogeneousPoint F} (hab : a ≠ b)
    (hNot : ¬ (homogeneousIncidence F).collinear a b c) :
    exteriorBracket a.val b.val c.val ≠ 0 := fun hZero => by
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
  exact hNot ⟨l, hToInc a.val (exteriorBracket_self13 a.val b.val),
                 hToInc b.val (exteriorBracket_self23 b.val a.val), hToInc c.val hZero⟩

theorem unique_join_field (p q : HomogeneousPoint F) (hpq : p ≠ q) :
    ExistsUnique (fun l : HomogeneousLine F =>
      incidentBool p.val l.val = true ∧ incidentBool q.val l.val = true) := by
  have hjne : dualLine (join p.val q.val) ≠ ⟨0, 0, 0⟩ := fun h =>
    join_ne_zero_of_ne hpq (LineCoordinates.ext (congrArg PointCoordinates.x h)
      (congrArg PointCoordinates.y h) (congrArg PointCoordinates.z h))
  rcases exists_canonical_of_ne_zero hjne with ⟨lp, s, hs, hEq⟩
  let l₀ : HomogeneousLine F := dualHomogeneousPoint lp
  have hIncOf : ∀ r : PointCoordinates F, incidencePairing r (join p.val q.val) = 0 →
      incidentBool r l₀.val = true := fun r hr => by
    have hjEq : join p.val q.val = dualPoint (scalePoint lp.val s) :=
      LineCoordinates.ext (congrArg PointCoordinates.x hEq)
        (congrArg PointCoordinates.y hEq) (congrArg PointCoordinates.z hEq)
    rw [hjEq, incidencePairing_scale_dual r lp.val s] at hr
    exact (incidentBool_eq_true_iff r l₀.val).mpr ((mul_eq_zero hr).resolve_left hs)
  refine ⟨l₀, ⟨hIncOf p.val (exteriorBracket_self13 p.val q.val),
               hIncOf q.val (exteriorBracket_self23 q.val p.val)⟩, fun m ⟨hpm, hqm⟩ => ?_⟩
  have hm0 : meet (join p.val q.val) m.val = ⟨0, 0, 0⟩ := by
    rw [grassmann_contraction, (incidentBool_eq_true_iff _ _).mp hpm, (incidentBool_eq_true_iff _ _).mp hqm]
    apply PointCoordinates.ext <;> unfold subtractPoints scalePoint <;> simp
  have hj0 : join (dualLine (join p.val q.val)) (dualLine m.val) = ⟨0, 0, 0⟩ :=
    LineCoordinates.ext (congrArg PointCoordinates.x hm0)
      (congrArg PointCoordinates.y hm0) (congrArg PointCoordinates.z hm0)
  rcases proportional_of_join_eq_zero hjne hj0 with ⟨t, ht⟩
  have hEq2 : (dualHomogeneousLine m).val = scalePoint lp.val (t * s) := by
    change dualLine m.val = _; rw [ht, hEq]
    apply PointCoordinates.ext <;> unfold scalePoint <;> exact (LawfulField.mul_assoc _ _ _).symm
  if hts : t * s = 0 then
    rw [hts] at hEq2
    exact absurd (hEq2.trans (PointCoordinates.ext (zero_mul _) (zero_mul _) (zero_mul _)))
      (canonical_ne_zero (dualHomogeneousLine m))
  else exact congrArg dualHomogeneousPoint (canonical_eq_of_scale hts hEq2).symm

end Proofs.Projective
