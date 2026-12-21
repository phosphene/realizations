module

public import Theory.Desargues
public import Proofs.Algebra.LawfulField
public import Proofs.Canonical
import Proofs.Algebra.FieldLemmas
import Proofs.Projective.Pairing
import Proofs.Projective.Exterior
import Proofs.Projective.Plane
import Proofs.Projective.MeetScaling
import Proofs.Projective.LineBasis
import Proofs.Projective.DesarguesHelpers
import Proofs.Projective.DesarguesDegenerate

public section

/-!
# Proofs.Projective.Desargues (Layer 3 — Universal Constructive Desargues's Theorem)

Proves `desargues_of_field : DesarguesAxiom (homogeneousIncidence F)` constructively
(`0 Classical.choice`) for EVERY `[LawfulField F]`. All algebraic helpers live behind
private `import`s (public DAG depth = 3).
-/

namespace Proofs.Projective

open Realizations Realizations.ProjectivePlane Theory.Incidence Theory.Desargues
open Proofs.Algebra Proofs.Algebra.LawfulField Proofs.Canonical

variable {F : Type} [ComputableField F] [LawfulField F]

/-- **Universal Constructive Desargues's Theorem** over EVERY `[LawfulField F]`. -/
theorem desargues_of_field : DesarguesAxiom (homogeneousIncidence F) := by
  intro a₁ b₁ c₁ a₂ b₂ c₂ o hPersp
  have hP := homogeneousIncidence_isProjectivePlane (F := F)
  rcases hPersp with ⟨⟨hab₁, hac₁, hbc₁, _⟩, ⟨hab₂, hac₂, hbc₂, _⟩, ha, hb, hc,
    la, lb, lc, hlab, hlac, hlbc, hola, ha1la, ha2la, holb, hb1lb, hb2lb, holc, hc1lc, hc2lc⟩
  rcases hP.unique_join a₁ b₁ hab₁ with ⟨ab₁, ⟨ha1ab, hb1ab⟩, _⟩
  rcases hP.unique_join a₂ b₂ hab₂ with ⟨ab₂, ⟨ha2ab, hb2ab⟩, _⟩
  rcases hP.unique_join b₁ c₁ hbc₁ with ⟨bc₁, ⟨hb1bc, hc1bc⟩, _⟩
  rcases hP.unique_join b₂ c₂ hbc₂ with ⟨bc₂, ⟨hb2bc, hc2bc⟩, _⟩
  rcases hP.unique_join c₁ a₁ hac₁.symm with ⟨ca₁, ⟨hc1ca, ha1ca⟩, _⟩
  rcases hP.unique_join c₂ a₂ hac₂.symm with ⟨ca₂, ⟨hc2ca, ha2ca⟩, _⟩
  have habNe : ab₁ ≠ ab₂ := side_lines_ne ha hb hlab ha1la ha2la hb1lb hb2lb ha1ab hb1ab ha2ab hb2ab
  have hbcNe : bc₁ ≠ bc₂ := side_lines_ne hb hc hlbc hb1lb hb2lb hc1lc hc2lc hb1bc hc1bc hb2bc hc2bc
  have hcaNe : ca₁ ≠ ca₂ := side_lines_ne hc ha hlac.symm hc1lc hc2lc ha1la ha2la hc1ca ha1ca hc2ca ha2ca
  rcases hP.unique_meet ab₁ ab₂ habNe with ⟨p, ⟨hp1, hp2⟩, _⟩
  rcases hP.unique_meet bc₁ bc₂ hbcNe with ⟨q, ⟨hq1, hq2⟩, _⟩
  rcases hP.unique_meet ca₁ ca₂ hcaNe with ⟨r, ⟨hr1, hr2⟩, _⟩
  refine ⟨p, q, r, ⟨ab₁, ab₂, habNe, ha1ab, hb1ab, ha2ab, hb2ab, hp1, hp2⟩,
    ⟨bc₁, bc₂, hbcNe, hb1bc, hc1bc, hb2bc, hc2bc, hq1, hq2⟩,
    ⟨ca₁, ca₂, hcaNe, hc1ca, ha1ca, hc2ca, ha2ca, hr1, hr2⟩, ?_⟩
  if hoa1 : o = a₁ then
    exact collinear_of_center_eq_first hoa1 hab₁ hac₁.symm habNe hcaNe holb hb1lb hb2lb holc hc1lc hc2lc
      ha1ab hb1ab hb2ab hp1 hp2 hq2 hc1ca ha1ca hc2ca hr1 hr2 hb2bc hc2bc
  else if hoa2 : o = a₂ then
    exact collinear_of_center_eq_first hoa2 hab₂ hac₂.symm habNe.symm hcaNe.symm holb hb2lb hb1lb holc hc2lc hc1lc
      ha2ab hb2ab hb1ab hp2 hp1 hq1 hc2ca ha2ca hc1ca hr2 hr1 hb1bc hc1bc
  else if hob1 : o = b₁ then
    have h := collinear_of_center_eq_first hob1 hbc₁ hab₁ hbcNe habNe holc hc1lc hc2lc hola ha1la ha2la
      hb1bc hc1bc hc2bc hq1 hq2 hr2 ha1ab hb1ab ha2ab hp1 hp2 hc2ca ha2ca
    rcases h with ⟨l, hql, hrl, hpl⟩
    exact ⟨l, hpl, hql, hrl⟩
  else if hob2 : o = b₂ then
    have h := collinear_of_center_eq_first hob2 hbc₂ hab₂ hbcNe.symm habNe.symm holc hc2lc hc1lc hola ha2la ha1la
      hb2bc hc2bc hc1bc hq2 hq1 hr1 ha2ab hb2ab ha1ab hp2 hp1 hc1ca ha1ca
    rcases h with ⟨l, hql, hrl, hpl⟩
    exact ⟨l, hpl, hql, hrl⟩
  else if hoc1 : o = c₁ then
    have h := collinear_of_center_eq_first hoc1 hac₁.symm hbc₁ hcaNe hbcNe hola ha1la ha2la holb hb1lb hb2lb
      hc1ca ha1ca ha2ca hr1 hr2 hp2 hb1bc hc1bc hb2bc hq1 hq2 ha2ab hb2ab
    rcases h with ⟨l, hrl, hpl, hql⟩
    exact ⟨l, hpl, hql, hrl⟩
  else if hoc2 : o = c₂ then
    have h := collinear_of_center_eq_first hoc2 hac₂.symm hbc₂ hcaNe.symm hbcNe.symm hola ha2la ha1la holb hb2lb hb1lb
      hc2ca ha2ca ha1ca hr2 hr1 hp1 hb2bc hc2bc hb1bc hq2 hq1 ha1ab hb1ab
    rcases h with ⟨l, hrl, hpl, hql⟩
    exact ⟨l, hpl, hql, hrl⟩
  else
    rcases ray_diff_of_distinct_rays hoa1 hoa2 ha hob1 hlab hola ha1la ha2la holb hb1lb with ⟨α₁, α₂, hα₁, hα₂, hA⟩
    rcases ray_diff_of_distinct_rays hob1 hob2 hb hoc1 hlbc holb hb1lb hb2lb holc hc1lc with ⟨β₁, β₂, hβ₁, hβ₂, hB⟩
    rcases ray_diff_of_distinct_rays hoc1 hoc2 hc hoa1 hlac.symm holc hc1lc hc2lc hola ha1la with ⟨γ₁, γ₂, hγ₁, hγ₂, hC⟩
    let p' := subtractPoints (scalePoint a₁.val α₁) (scalePoint b₁.val β₁)
    let q' := subtractPoints (scalePoint b₁.val β₁) (scalePoint c₁.val γ₁)
    let r' := subtractPoints (scalePoint c₁.val γ₁) (scalePoint a₁.val α₁)
    have hp2' : incidencePairing p' ab₂.val = 0 := by
      rw [show p' = subtractPoints (scalePoint a₂.val α₂) (scalePoint b₂.val β₂) from scale_diff_eq hA hB]
      exact pairing_sub_zero ha2ab hb2ab
    have hq2' : incidencePairing q' bc₂.val = 0 := by
      rw [show q' = subtractPoints (scalePoint b₂.val β₂) (scalePoint c₂.val γ₂) from scale_diff_eq hB hC]
      exact pairing_sub_zero hb2bc hc2bc
    have hr2' : incidencePairing r' ca₂.val = 0 := by
      rw [show r' = subtractPoints (scalePoint c₂.val γ₂) (scalePoint a₂.val α₂) from scale_diff_eq hC hA]
      exact pairing_sub_zero hc2ca ha2ca
    rcases scale_diag_of_meet (sub_scale_ne_zero hα₁ hβ₁ hab₁) habNe (pairing_sub_zero ha1ab hb1ab) hp2' hp1 hp2 with ⟨sp, hsp, hPp⟩
    rcases scale_diag_of_meet (sub_scale_ne_zero hβ₁ hγ₁ hbc₁) hbcNe (pairing_sub_zero hb1bc hc1bc) hq2' hq1 hq2 with ⟨sq, hsq, hQq⟩
    rcases scale_diag_of_meet (sub_scale_ne_zero hγ₁ hα₁ hac₁.symm) hcaNe (pairing_sub_zero hc1ca ha1ca) hr2' hr1 hr2 with ⟨sr, hsr, hRr⟩
    have hSum0 : addPoints (addPoints p' q') r' = ⟨0, 0, 0⟩ := by
      have c0 : ∀ x y z : F, ((x - y) + (y - z)) + (z - x) = 0 := fun x y z => by
        simp only [LawfulField.sub_eq_add_neg]
        have : ((x + -y) + (y + -z)) + (z + -x) = (x + -x) + ((-y + y) + (-z + z)) := by ac_rfl
        rw [this, LawfulField.add_neg_cancel, neg_add_cancel, neg_add_cancel, LawfulField.add_zero, LawfulField.add_zero]
      apply PointCoordinates.ext <;> dsimp only [p', q', r', addPoints, subtractPoints] <;> exact c0 _ _ _
    have hDet0 := bracket_sum_zero hSum0
    dsimp only [p', q', r'] at hDet0
    rw [hPp, hQq, hRr, exteriorBracket_scale_1, exteriorBracket_scale_2, exteriorBracket_scale_3] at hDet0
    exact collinear_of_exteriorBracket_eq_zero
      ((mul_eq_zero ((mul_eq_zero ((mul_eq_zero hDet0).resolve_left hsp)).resolve_left hsq)).resolve_left hsr)

end Proofs.Projective
