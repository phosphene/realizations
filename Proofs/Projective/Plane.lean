import Proofs.Projective.Collinear

/-!
# Proofs.Projective.Plane (Layer 3 — Parametric Constructive `ProjectivePlane`)

Proves ONCE constructively (`0 Classical.choice`) for EVERY `[LawfulField F]` that
`(HomogeneousPoint F, HomogeneousLine F)` with exact bilinear `incidentBool` forms a
`Theory.Incidence.ProjectivePlane`, plus `exteriorBracket_ne_zero_of_not_collinear`.
-/

namespace Proofs.Projective

open Realizations
open Realizations.ProjectivePlane
open Theory.Incidence
open Proofs.Algebra
open Proofs.Algebra.LawfulField
open Proofs.Canonical

variable {F : Type} [ComputableField F] [LawfulField F]

/-- **Parametric Certified `ProjectivePlane`** over any constructive `[LawfulField F]`. -/
instance instProjectivePlane : ProjectivePlane (HomogeneousPoint F) (HomogeneousLine F) where
  incident p l := incidentBool p.val l.val = true
  unique_join := unique_join_field
  unique_meet l m hlm := by
    rcases unique_join_field (dualHomogeneousLine l) (dualHomogeneousLine m)
      (fun h => hlm (congrArg dualHomogeneousPoint h)) with ⟨pL, ⟨hl, hm⟩, hUniq⟩
    have swap : ∀ (p : HomogeneousPoint F) (k : HomogeneousLine F),
        incidentBool p.val k.val = true ↔
        incidentBool (dualHomogeneousLine k).val (dualHomogeneousPoint p).val = true :=
      fun p k => by
        rw [incidentBool_eq_true_iff, incidentBool_eq_true_iff]
        exact (incidencePairing_dual p.val k.val).symm ▸ Iff.rfl
    refine ⟨dualHomogeneousLine pL, ⟨(swap _ _).mpr hl, (swap _ _).mpr hm⟩, fun q ⟨hql, hqm⟩ => ?_⟩
    exact congrArg dualHomogeneousLine (hUniq (dualHomogeneousPoint q) ⟨(swap _ _).mp hql, (swap _ _).mp hqm⟩)
  non_degenerate_quadrangle := by
    let p1 : HomogeneousPoint F := ⟨⟨1, 0, 0⟩, by simp [isCanonicalPoint]⟩
    let p2 : HomogeneousPoint F := ⟨⟨0, 1, 0⟩, by simp [isCanonicalPoint]⟩
    let p3 : HomogeneousPoint F := ⟨⟨0, 0, 1⟩, by simp [isCanonicalPoint]⟩
    let p4 : HomogeneousPoint F := ⟨⟨1, 1, 1⟩, by simp [isCanonicalPoint]⟩
    have h10 : (1 : F) ≠ 0 := LawfulField.one_ne_zero
    have hne : ∀ (a b : HomogeneousPoint F), a.val.x ≠ b.val.x ∨ a.val.y ≠ b.val.y ∨ a.val.z ≠ b.val.z → a ≠ b :=
      fun a b h heq => by
        rcases h with hx | hy | hz
        · exact hx (congrArg (·.val.x) heq)
        · exact hy (congrArg (·.val.y) heq)
        · exact hz (congrArg (·.val.z) heq)
    have hnc : ∀ (a b c : HomogeneousPoint F), exteriorBracket a.val b.val c.val ≠ 0 →
        ¬ @collinear (HomogeneousPoint F) (HomogeneousLine F)
          ⟨fun p l => incidentBool p.val l.val = true⟩ a b c :=
      fun _ _ _ hDet ⟨_, ha, hb, hc⟩ => hDet (exteriorBracket_eq_zero_of_incident ha hb hc)
    refine ⟨p1, p2, p3, p4,
      hne p1 p2 (Or.inl h10), hne p1 p3 (Or.inl h10), hne p1 p4 (Or.inr (Or.inl h10.symm)),
      hne p2 p3 (Or.inr (Or.inl h10)), hne p2 p4 (Or.inl h10.symm), hne p3 p4 (Or.inl h10.symm),
      hnc p1 p2 p3 (by dsimp only [p1, p2, p3, exteriorBracket, incidencePairing, join]; simp [h10]),
      hnc p1 p2 p4 (by dsimp only [p1, p2, p4, exteriorBracket, incidencePairing, join]; simp [h10]),
      hnc p1 p3 p4 (by dsimp only [p1, p3, p4, exteriorBracket, incidencePairing, join]; simp [neg_ne_zero h10]),
      hnc p2 p3 p4 (by dsimp only [p2, p3, p4, exteriorBracket, incidencePairing, join]; simp [h10])⟩

theorem exteriorBracket_ne_zero_of_not_collinear {a b c : HomogeneousPoint F} (hab : a ≠ b)
    (hNot : ¬ @collinear (HomogeneousPoint F) (HomogeneousLine F) _ a b c) :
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

end Proofs.Projective
