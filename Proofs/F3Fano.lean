import Theory.Configurations
import Proofs.F3Cramer

/-!
# Proofs.F3Fano (Layer 3 — Universal `FanoAxiom` Proof for ℙ²(𝔽₃))

Proves `FanoAxiom (HomogeneousPoint F3) (HomogeneousLine F3)` constructively (Option B: universal over ALL
complete quadrangles in ℙ²(𝔽₃), zero `Classical.choice`, zero 13⁴ brute force) using
`Proofs.F3Cramer.cramer_f3` and `Proofs.F3Cramer.det3_diagonals_f3`.
-/

namespace Proofs.F3Fano

open Realizations Realizations.ProjectivePlane Theory.Incidence Theory.Configurations
open Proofs.Canonical Proofs.F3Field Proofs.F3ProjectivePlane Proofs.F3Det3
open Proofs.F3Collinear Proofs.F3Cramer

private theorem dot3_eq_zero_of_inc {p : HomogeneousPoint F3} {l : HomogeneousLine F3}
    (h : instProjectivePlaneF3.incident p l) : dot3 p.val l.val = 0 :=
  beq_iff_eq.mp h

private theorem scale_diag_of_meet {V' : PointCoordinates F3} {X : HomogeneousPoint F3} {l₁ l₂ : HomogeneousLine F3}
    (hVne : V' ≠ ⟨0, 0, 0⟩) (hlne : l₁ ≠ l₂)
    (hVl1 : dot3 V' l₁.val = 0) (hVl2 : dot3 V' l₂.val = 0)
    (hXl1 : instProjectivePlaneF3.incident X l₁) (hXl2 : instProjectivePlaneF3.incident X l₂) :
    ∃ s : F3, s ≠ 0 ∧ V' = smul3 s X.val := by
  rcases exists_canonical_of_ne_zero hVne with ⟨V, s, hs, hVs⟩
  have hV1 : instProjectivePlaneF3.incident V l₁ :=
    beq_iff_eq.mpr ((f3_mul_eq_zero (show s * dot3 V.val l₁.val = 0 by rw [← dot3_smul3, ← hVs]; exact hVl1)).resolve_left hs)
  have hV2 : instProjectivePlaneF3.incident V l₂ :=
    beq_iff_eq.mpr ((f3_mul_eq_zero (show s * dot3 V.val l₂.val = 0 by rw [← dot3_smul3, ← hVs]; exact hVl2)).resolve_left hs)
  rcases instProjectivePlaneF3.unique_meet l₁ l₂ hlne with ⟨_, _, hUniq⟩
  exact ⟨s, hs, ((hUniq V ⟨hV1, hV2⟩).trans (hUniq X ⟨hXl1, hXl2⟩).symm) ▸ hVs⟩

private theorem dot3_comb_zero {α β : F3} {u v : HomogeneousPoint F3} {l : HomogeneousLine F3}
    (hu : instProjectivePlaneF3.incident u l) (hv : instProjectivePlaneF3.incident v l) :
    dot3 (add3 (smul3 α u.val) (smul3 β v.val)) l.val = 0 := by
  rw [dot3_add3, dot3_smul3, dot3_smul3, dot3_eq_zero_of_inc hu, dot3_eq_zero_of_inc hv,
      f3_mul_zero, f3_mul_zero, f3_add_zero]

/-- **Universal Fano's Axiom for ℙ²(𝔽₃) (`CHAR-002` Option B):**
    Every complete quadrangle in ℙ²(𝔽₃) has non-collinear diagonal points. -/
theorem fano_axiom_true_f3 : FanoAxiom (HomogeneousPoint F3) (HomogeneousLine F3) := by
  intro a b c d p q r hQuad hDiag hCol
  rcases hQuad with ⟨hab, hac, had, hbc, hbd, hcd, hABC, hABD, hACD, hBCD⟩
  rcases hDiag with ⟨⟨ab, cd, habcd, ha1, hb1, hc1, hd1, hp1, hp2⟩,
                     ⟨ac, bd, hacbd, ha2, hc2, hb2, hd2, hq1, hq2⟩,
                     ⟨ad, bc, hadbc, ha3, hd3, hb3, hc3, hr1, hr2⟩⟩
  let Δ := det3 a.val b.val c.val; let α := det3 d.val b.val c.val
  let β := det3 a.val d.val c.val; let γ := det3 a.val b.val d.val
  have hΔ : Δ ≠ 0 := det3_ne_zero_of_not_collinear hab hABC
  have hα : α ≠ 0 := fun hz => det3_ne_zero_of_not_collinear hbc hBCD
    (by rw [det3_cyclic, det3_cyclic]; exact hz)
  have hβ : β ≠ 0 := fun hz => det3_ne_zero_of_not_collinear hac hACD
    (by rw [det3_cyclic, det3_swap12, ← det3_cyclic]; exact congrArg Neg.neg hz)
  have hγ : γ ≠ 0 := det3_ne_zero_of_not_collinear hab hABD
  have hCram := cramer_f3 (d := d) hab hbc (Ne.symm hac) hABC
  let P' := add3 (smul3 α a.val) (smul3 β b.val)
  let Q' := add3 (smul3 α a.val) (smul3 γ c.val)
  let R' := add3 (smul3 β b.val) (smul3 γ c.val)
  have hDet : det3 P' Q' R' ≠ 0 := by
    rw [det3_diagonals_f3]; exact f3_mul_ne_zero (f3_mul_ne_zero (f3_mul_ne_zero hα hβ) hγ) hΔ
  have hPne : P' ≠ ⟨0, 0, 0⟩ := fun h => hDet (by rw [h]; unfold det3 dot3 join; simp [f3_zero_mul, f3_sub_self, f3_add_zero])
  have hQne : Q' ≠ ⟨0, 0, 0⟩ := fun h => hDet (by rw [h]; unfold det3 dot3 join; simp [f3_zero_mul, f3_mul_zero, f3_sub_self, f3_add_zero])
  have hRne : R' ≠ ⟨0, 0, 0⟩ := fun h => hDet (by rw [h]; unfold det3 dot3; simp [f3_mul_zero, f3_add_zero])
  have hPcd : dot3 P' cd.val = 0 := by
    have h1 := congrArg (dot3 · cd.val) hCram
    rw [dot3_smul3, dot3_add3, dot3_add3, dot3_smul3, dot3_smul3, dot3_smul3,
        dot3_eq_zero_of_inc hd1, dot3_eq_zero_of_inc hc1, f3_mul_zero, f3_mul_zero, f3_add_zero] at h1
    rw [dot3_add3, dot3_smul3, dot3_smul3]; exact h1.symm
  have hQbd : dot3 Q' bd.val = 0 := by
    have h1 := congrArg (dot3 · bd.val) hCram
    rw [dot3_smul3, dot3_add3, dot3_add3, dot3_smul3, dot3_smul3, dot3_smul3,
        dot3_eq_zero_of_inc hd2, dot3_eq_zero_of_inc hb2, f3_mul_zero, f3_mul_zero, f3_zero_add] at h1
    rw [dot3_add3, dot3_smul3, dot3_smul3]; exact h1.symm
  have hRad : dot3 R' ad.val = 0 := by
    have h1 := congrArg (dot3 · ad.val) hCram
    rw [dot3_smul3, dot3_add3, dot3_add3, dot3_smul3, dot3_smul3, dot3_smul3,
        dot3_eq_zero_of_inc hd3, dot3_eq_zero_of_inc ha3, f3_mul_zero, f3_mul_zero, f3_zero_add] at h1
    rw [dot3_add3, dot3_smul3, dot3_smul3]; exact h1.symm
  rcases scale_diag_of_meet hPne habcd (dot3_comb_zero ha1 hb1) hPcd hp1 hp2 with ⟨sp, _, hPp⟩
  rcases scale_diag_of_meet hQne hacbd (dot3_comb_zero ha2 hc2) hQbd hq1 hq2 with ⟨sq, _, hQq⟩
  rcases scale_diag_of_meet hRne hadbc hRad (dot3_comb_zero hb3 hc3) hr1 hr2 with ⟨sr, _, hRr⟩
  rcases hCol with ⟨l, hpl, hql, hrl⟩
  have h0 : det3 p.val q.val r.val = 0 :=
    det3_zero_of_collinear (dot3_eq_zero_of_inc hpl) (dot3_eq_zero_of_inc hql) (dot3_eq_zero_of_inc hrl)
  rw [hPp, hQq, hRr, det3_smul3_1, det3_smul3_2, det3_smul3_3, h0, f3_mul_zero, f3_mul_zero, f3_mul_zero] at hDet
  exact hDet rfl

end Proofs.F3Fano
