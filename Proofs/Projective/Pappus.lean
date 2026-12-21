module

public import Theory.Pappus
public import Proofs.Algebra.LawfulField
public import Proofs.Canonical
import Proofs.Algebra.FieldLemmas
import Proofs.Projective.Pairing
import Proofs.Projective.Exterior
import Proofs.Projective.CanonicalProps
import Proofs.Projective.Collinear
import Proofs.Projective.Plane
import Proofs.Projective.MeetScaling
import Proofs.Projective.LineBasis
import Proofs.Projective.PappusHelpers

public section

/-!
# Proofs.Projective.Pappus (Layer 3 — Universal Constructive Pappus's Hexagon Theorem)

Proves `pappus_of_field : PappusAxiom (homogeneousIncidence F)` constructively
(`0 Classical.choice`) for EVERY `[LawfulField F]`. All algebraic helpers live behind
private `import`s (public DAG depth = 3).
-/

namespace Proofs.Projective

open Realizations Realizations.ProjectivePlane Theory.Incidence Theory.Pappus
open Proofs.Algebra Proofs.Algebra.LawfulField Proofs.Canonical

variable {F : Type} [ComputableField F] [LawfulField F]

private theorem pairing_scaled_comb {u v : HomogeneousPoint F} {l : HomogeneousLine F}
    {s₁ s₂ c₁ c₂ : F} {u' v' : PointCoordinates F}
    (hu' : scalePoint u.val s₁ = u') (hv' : scalePoint v.val s₂ = v')
    (hu : (homogeneousIncidence F).incident u l) (hv : (homogeneousIncidence F).incident v l) :
    incidencePairing (addPoints (scalePoint u' c₁) (scalePoint v' c₂)) l.val = 0 := by
  rw [← hu', ← hv', scalePoint_scalePoint, scalePoint_scalePoint]
  exact pairing_comb_zero hu hv

private theorem sub_ne_zero_of_ne {x y : F} (h : x ≠ y) : x - y ≠ 0 := fun h0 =>
  h (eq_of_sub_eq_zero h0)

/-- **Universal Constructive Pappus's Hexagon Theorem** over EVERY `[LawfulField F]`. -/
theorem pappus_of_field : PappusAxiom (homogeneousIncidence F) := by
  intro l m a₁ a₂ a₃ b₁ b₂ b₃ p q r hCfg hCross
  have hP := homogeneousIncidence_isProjectivePlane (F := F)
  rcases hCfg with ⟨hlm, ha12, ha13, ha23, hb12, hb13, hb23,
    ha1l, ha2l, ha3l, ha1nm, ha2nm, ha3nm, hb1m, hb2m, hb3m, hb1nl, hb2nl, hb3nl⟩
  rcases hCross with ⟨⟨u1, v1, huv1, ha1u1, hb2u1, ha2v1, hb1v1, hpu1, hpv1⟩,
                      ⟨u2, v2, huv2, ha1u2, hb3u2, ha3v2, hb1v2, hqu2, hqv2⟩,
                      ⟨u3, v3, huv3, ha2u3, hb3u3, ha3v3, hb2v3, hru3, hrv3⟩⟩
  rcases hP.unique_meet l m hlm with ⟨o, ⟨hol, hom⟩, _⟩
  have hoa1 : o ≠ a₁ := fun h => ha1nm (h ▸ hom)
  have hoa2 : o ≠ a₂ := fun h => ha2nm (h ▸ hom)
  have hoa3 : o ≠ a₃ := fun h => ha3nm (h ▸ hom)
  have hob1 : o ≠ b₁ := fun h => hb1nl (h ▸ hol)
  have hob2 : o ≠ b₂ := fun h => hb2nl (h ▸ hol)
  have hob3 : o ≠ b₃ := fun h => hb3nl (h ▸ hol)
  have hDet : exteriorBracket o.val a₁.val b₁.val ≠ 0 :=
    exteriorBracket_ne_zero_of_not_collinear hoa1 fun ⟨k, hok, ha1k, hb1k⟩ => by
      rcases hP.unique_join o a₁ hoa1 with ⟨_, _, hU⟩
      exact hb1nl (((hU k ⟨hok, ha1k⟩).trans (hU l ⟨hol, ha1l⟩).symm) ▸ hb1k)
  rcases line_coord_of_collinear hoa1 hoa2 ha12 hol ha1l ha2l hb1nl with ⟨sa2, x2, hsa2, hx2, hA2⟩
  rcases line_coord_of_collinear hoa1 hoa3 ha13 hol ha1l ha3l hb1nl with ⟨sa3, x3, hsa3, hx3, hA3⟩
  rcases line_coord_of_collinear hob1 hob2 hb12 hom hb1m hb2m ha1nm with ⟨sb2, y2, hsb2, hy2, hB2⟩
  rcases line_coord_of_collinear hob1 hob3 hb13 hom hb1m hb3m ha1nm with ⟨sb3, y3, hsb3, hy3, hB3⟩
  have hxNe : x3 ≠ x2 := fun hEq => by
    rw [hEq, ← hA2] at hA3
    have hSc : a₃.val = scalePoint a₂.val (ComputableField.inv sa3 * sa2) := by
      have h1 := congrArg (scalePoint · (ComputableField.inv sa3)) hA3
      rwa [scalePoint_scalePoint, scalePoint_scalePoint, inv_mul_cancel hsa3, scalePoint_one] at h1
    exact ha23 (canonical_eq_of_scale (mul_ne_zero (inv_ne_zero hsa3) hsa2) hSc)
  let p' := addPoints (scalePoint o.val (x2 * y2)) (addPoints (scalePoint a₁.val y2) (scalePoint b₁.val x2))
  let q' := addPoints (scalePoint o.val (x3 * y3)) (addPoints (scalePoint a₁.val y3) (scalePoint b₁.val x3))
  let r' := subtractPoints q' p'
  have hP1 : incidencePairing p' u1.val = 0 := by
    dsimp only [p']
    rw [(pappus_basis_comb x2 y2 o.val a₁.val b₁.val).1]
    exact pairing_scaled_comb (scalePoint_one a₁.val) hB2 ha1u1 hb2u1
  have hP2 : incidencePairing p' v1.val = 0 := by
    dsimp only [p']
    rw [(pappus_basis_comb x2 y2 o.val a₁.val b₁.val).2]
    exact pairing_scaled_comb hA2 (scalePoint_one b₁.val) ha2v1 hb1v1
  have hQ1 : incidencePairing q' u2.val = 0 := by
    dsimp only [q']
    rw [(pappus_basis_comb x3 y3 o.val a₁.val b₁.val).1]
    exact pairing_scaled_comb (scalePoint_one a₁.val) hB3 ha1u2 hb3u2
  have hQ2 : incidencePairing q' v2.val = 0 := by
    dsimp only [q']
    rw [(pappus_basis_comb x3 y3 o.val a₁.val b₁.val).2]
    exact pairing_scaled_comb hA3 (scalePoint_one b₁.val) ha3v2 hb1v2
  have hR1 : incidencePairing r' u3.val = 0 := by
    dsimp only [r', q', p']
    rw [(pappus_diff_comb x2 x3 y2 y3 o.val a₁.val b₁.val).1]
    exact pairing_scaled_comb hA2 hB3 ha2u3 hb3u3
  have hR2 : incidencePairing r' v3.val = 0 := by
    dsimp only [r', q', p']
    rw [(pappus_diff_comb x2 x3 y2 y3 o.val a₁.val b₁.val).2]
    exact pairing_scaled_comb hA3 hB2 ha3v3 hb2v3
  have hRne : r' ≠ ⟨0, 0, 0⟩ := by
    have hForm : r' = addPoints (scalePoint o.val (x3 * y3 - x2 * y2))
        (addPoints (scalePoint a₁.val (y3 - y2)) (scalePoint b₁.val (x3 - x2))) := by
      apply PointCoordinates.ext <;> dsimp only [r', q', p', subtractPoints, addPoints, scalePoint] <;>
        (simp only [sub_mul]; simp only [LawfulField.sub_eq_add_neg, neg_add]; ac_rfl)
    rw [hForm]
    exact basis_nonzero hDet (sub_ne_zero_of_ne hxNe)
  rcases scale_diag_of_meet (basis_nonzero hDet hx2) huv1 hP1 hP2 hpu1 hpv1 with ⟨sp, hsp, hPp⟩
  rcases scale_diag_of_meet (basis_nonzero hDet hx3) huv2 hQ1 hQ2 hqu2 hqv2 with ⟨sq, hsq, hQq⟩
  rcases scale_diag_of_meet hRne huv3 hR1 hR2 hru3 hrv3 with ⟨sr, hsr, hRr⟩
  have hDet0 : exteriorBracket p' q' r' = 0 := by
    change exteriorBracket p' q' (subtractPoints q' p') = 0
    rw [exteriorBracket_subtract_3, exteriorBracket_self23, exteriorBracket_self13, sub_self]
  rw [hRr] at hDet0
  dsimp only [p', q'] at hDet0
  rw [hPp, hQq, exteriorBracket_scale_1, exteriorBracket_scale_2, exteriorBracket_scale_3] at hDet0
  exact collinear_of_exteriorBracket_eq_zero
    ((mul_eq_zero ((mul_eq_zero ((mul_eq_zero hDet0).resolve_left hsp)).resolve_left hsq)).resolve_left hsr)

end Proofs.Projective
