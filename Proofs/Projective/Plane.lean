module

public import Theory.Incidence
public import Proofs.Algebra.LawfulField
public import Proofs.Canonical
import Proofs.Algebra.FieldLemmas
import Proofs.Projective.Pairing
import Proofs.Projective.Exterior
import Proofs.Projective.Collinear

public section

/-!
# Proofs.Projective.Plane (Layer 3 — Parametric Constructive `IsProjectivePlane`)

Proves ONCE constructively (`0 Classical.choice`) for EVERY `[LawfulField F]` that
`homogeneousIncidence F` forms a `Theory.Incidence.IsProjectivePlane`. All Grassmann
machinery (`Pairing`, `Exterior`, `Collinear`) stays behind private `import`s.
-/

namespace Proofs.Projective

open Realizations
open Realizations.ProjectivePlane
open Theory.Incidence
open Proofs.Algebra
open Proofs.Algebra.LawfulField
open Proofs.Canonical

variable {F : Type} [ComputableField F] [LawfulField F]

/-- **Parametric Certified `IsProjectivePlane`** over any constructive `[LawfulField F]`. -/
theorem homogeneousIncidence_isProjectivePlane :
    IsProjectivePlane (homogeneousIncidence F) where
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
    have hne : ∀ (a b : HomogeneousPoint F),
        a.val.x ≠ b.val.x ∨ a.val.y ≠ b.val.y ∨ a.val.z ≠ b.val.z → a ≠ b :=
      fun _ _ h heq => by
        rcases h with hx | hy | hz
        · exact hx (congrArg (·.val.x) heq)
        · exact hy (congrArg (·.val.y) heq)
        · exact hz (congrArg (·.val.z) heq)
    have hnc : ∀ (a b c : HomogeneousPoint F), exteriorBracket a.val b.val c.val ≠ 0 →
        ¬ (homogeneousIncidence F).collinear a b c :=
      fun _ _ _ hDet ⟨_, ha, hb, hc⟩ => hDet (exteriorBracket_eq_zero_of_incident ha hb hc)
    refine ⟨p1, p2, p3, p4,
      hne p1 p2 (Or.inl h10), hne p1 p3 (Or.inl h10), hne p1 p4 (Or.inr (Or.inl h10.symm)),
      hne p2 p3 (Or.inr (Or.inl h10)), hne p2 p4 (Or.inl h10.symm), hne p3 p4 (Or.inl h10.symm),
      hnc p1 p2 p3 (by dsimp only [p1, p2, p3, exteriorBracket, incidencePairing, join]; simp [h10]),
      hnc p1 p2 p4 (by dsimp only [p1, p2, p4, exteriorBracket, incidencePairing, join]; simp [h10]),
      hnc p1 p3 p4 (by dsimp only [p1, p3, p4, exteriorBracket, incidencePairing, join]; simp [neg_ne_zero h10]),
      hnc p2 p3 p4 (by dsimp only [p2, p3, p4, exteriorBracket, incidencePairing, join]; simp [h10])⟩

end Proofs.Projective
