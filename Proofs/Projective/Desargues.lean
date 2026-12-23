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
(`0 Classical.choice`) for EVERY `[LawfulField F]`, cleanly separating degenerate
vertex-center coincidence (`CenterCase`) from the generic ray-difference proof
(`desargues_generic`) with zero `if ... else if ... else` ladders.
-/

namespace Proofs.Projective

open Realizations Realizations.ProjectivePlane Theory.Incidence Theory.Desargues
open Proofs.Algebra Proofs.Algebra.LawfulField Proofs.Canonical

variable {F : Type} [ComputableField F] [LawfulField F]

/-- Exhaustive flat classification of whether the perspectivity center `o` coincides with
    any triangle vertex or is distinct from all six vertices (`generic`). -/
private inductive CenterCase {P : Type} (o a₁ a₂ b₁ b₂ c₁ c₂ : P) : Prop where
  | eqA1 (h : o = a₁)
  | eqA2 (h : o = a₂)
  | eqB1 (h : o = b₁)
  | eqB2 (h : o = b₂)
  | eqC1 (h : o = c₁)
  | eqC2 (h : o = c₂)
  | generic (ha1 : o ≠ a₁) (ha2 : o ≠ a₂) (hb1 : o ≠ b₁)
            (hb2 : o ≠ b₂) (hc1 : o ≠ c₁) (hc2 : o ≠ c₂)

private theorem classifyCenter {P : Type} [DecidableEq P] (o a₁ a₂ b₁ b₂ c₁ c₂ : P) :
    CenterCase o a₁ a₂ b₁ b₂ c₁ c₂ := by
  by_cases ha1 : o = a₁; · exact .eqA1 ha1
  by_cases ha2 : o = a₂; · exact .eqA2 ha2
  by_cases hb1 : o = b₁; · exact .eqB1 hb1
  by_cases hb2 : o = b₂; · exact .eqB2 hb2
  by_cases hc1 : o = c₁; · exact .eqC1 hc1
  by_cases hc2 : o = c₂; · exact .eqC2 hc2
  exact .generic ha1 ha2 hb1 hb2 hc1 hc2

private theorem collinear_cycle_bca {I : IncidenceStructure} {p q r : I.Point}
    (h : I.collinear q r p) : I.collinear p q r := by
  obtain ⟨l, hql, hrl, hpl⟩ := h
  exact ⟨l, hpl, hql, hrl⟩

private theorem collinear_cycle_cab {I : IncidenceStructure} {p q r : I.Point}
    (h : I.collinear r p q) : I.collinear p q r := by
  obtain ⟨l, hrl, hpl, hql⟩ := h
  exact ⟨l, hpl, hql, hrl⟩

/-- Generic Desargues axis collinearity when `o` is distinct from all six triangle vertices. -/
private theorem desargues_generic
    {a₁ b₁ c₁ a₂ b₂ c₂ o p q r : HomogeneousPoint F}
    {la lb lc ab₁ ab₂ bc₁ bc₂ ca₁ ca₂ : HomogeneousLine F}
    (hab₁ : a₁ ≠ b₁) (hac₁ : a₁ ≠ c₁) (hbc₁ : b₁ ≠ c₁)
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) (hc : c₁ ≠ c₂)
    (hlab : la ≠ lb) (hlac : la ≠ lc) (hlbc : lb ≠ lc)
    (habNe : ab₁ ≠ ab₂) (hbcNe : bc₁ ≠ bc₂) (hcaNe : ca₁ ≠ ca₂)
    (hoa1 : o ≠ a₁) (hoa2 : o ≠ a₂) (hob1 : o ≠ b₁)
    (hob2 : o ≠ b₂) (hoc1 : o ≠ c₁) (hoc2 : o ≠ c₂)
    (hola : (homogeneousIncidence F).incident o la)
    (ha1la : (homogeneousIncidence F).incident a₁ la)
    (ha2la : (homogeneousIncidence F).incident a₂ la)
    (holb : (homogeneousIncidence F).incident o lb)
    (hb1lb : (homogeneousIncidence F).incident b₁ lb)
    (hb2lb : (homogeneousIncidence F).incident b₂ lb)
    (holc : (homogeneousIncidence F).incident o lc)
    (hc1lc : (homogeneousIncidence F).incident c₁ lc)
    (hc2lc : (homogeneousIncidence F).incident c₂ lc)
    (ha1ab : (homogeneousIncidence F).incident a₁ ab₁)
    (hb1ab : (homogeneousIncidence F).incident b₁ ab₁)
    (ha2ab : (homogeneousIncidence F).incident a₂ ab₂)
    (hb2ab : (homogeneousIncidence F).incident b₂ ab₂)
    (hb1bc : (homogeneousIncidence F).incident b₁ bc₁)
    (hc1bc : (homogeneousIncidence F).incident c₁ bc₁)
    (hb2bc : (homogeneousIncidence F).incident b₂ bc₂)
    (hc2bc : (homogeneousIncidence F).incident c₂ bc₂)
    (hc1ca : (homogeneousIncidence F).incident c₁ ca₁)
    (ha1ca : (homogeneousIncidence F).incident a₁ ca₁)
    (hc2ca : (homogeneousIncidence F).incident c₂ ca₂)
    (ha2ca : (homogeneousIncidence F).incident a₂ ca₂)
    (hp1 : (homogeneousIncidence F).incident p ab₁)
    (hp2 : (homogeneousIncidence F).incident p ab₂)
    (hq1 : (homogeneousIncidence F).incident q bc₁)
    (hq2 : (homogeneousIncidence F).incident q bc₂)
    (hr1 : (homogeneousIncidence F).incident r ca₁)
    (hr2 : (homogeneousIncidence F).incident r ca₂) :
    (homogeneousIncidence F).collinear p q r := by
  obtain ⟨α₁, α₂, hα₁, _, hA⟩ := ray_diff_of_distinct_rays hoa1 hoa2 ha hob1 hlab hola ha1la ha2la holb hb1lb
  obtain ⟨β₁, β₂, hβ₁, _, hB⟩ := ray_diff_of_distinct_rays hob1 hob2 hb hoc1 hlbc holb hb1lb hb2lb holc hc1lc
  obtain ⟨γ₁, γ₂, hγ₁, _, hC⟩ := ray_diff_of_distinct_rays hoc1 hoc2 hc hoa1 hlac.symm holc hc1lc hc2lc hola ha1la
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
  obtain ⟨sp, hsp, hPp⟩ := scale_diag_of_meet (sub_scale_ne_zero hα₁ hβ₁ hab₁) habNe (pairing_sub_zero ha1ab hb1ab) hp2' hp1 hp2
  obtain ⟨sq, hsq, hQq⟩ := scale_diag_of_meet (sub_scale_ne_zero hβ₁ hγ₁ hbc₁) hbcNe (pairing_sub_zero hb1bc hc1bc) hq2' hq1 hq2
  obtain ⟨sr, hsr, hRr⟩ := scale_diag_of_meet (sub_scale_ne_zero hγ₁ hα₁ hac₁.symm) hcaNe (pairing_sub_zero hc1ca ha1ca) hr2' hr1 hr2
  have hDet0 := bracket_subtract_cycle (scalePoint a₁.val α₁) (scalePoint b₁.val β₁) (scalePoint c₁.val γ₁)
  rw [hPp, hQq, hRr, exteriorBracket_scale_1, exteriorBracket_scale_2, exteriorBracket_scale_3] at hDet0
  exact collinear_of_exteriorBracket_eq_zero
    ((mul_eq_zero ((mul_eq_zero ((mul_eq_zero hDet0).resolve_left hsp)).resolve_left hsq)).resolve_left hsr)

/-- **Universal Constructive Desargues's Theorem** over EVERY `[LawfulField F]`. -/
theorem desargues_of_field : DesarguesAxiom (homogeneousIncidence F) := by
  intro a₁ b₁ c₁ a₂ b₂ c₂ o hPersp
  have hP := homogeneousIncidence_isProjectivePlane (F := F)
  rcases hPersp with ⟨⟨hab₁, hac₁, hbc₁, _⟩, ⟨hab₂, hac₂, hbc₂, _⟩, ha, hb, hc,
    la, lb, lc, hlab, hlac, hlbc, hola, ha1la, ha2la, holb, hb1lb, hb2lb, holc, hc1lc, hc2lc⟩
  obtain ⟨ab₁, ⟨ha1ab, hb1ab⟩, _⟩ := hP.unique_join a₁ b₁ hab₁
  obtain ⟨ab₂, ⟨ha2ab, hb2ab⟩, _⟩ := hP.unique_join a₂ b₂ hab₂
  obtain ⟨bc₁, ⟨hb1bc, hc1bc⟩, _⟩ := hP.unique_join b₁ c₁ hbc₁
  obtain ⟨bc₂, ⟨hb2bc, hc2bc⟩, _⟩ := hP.unique_join b₂ c₂ hbc₂
  obtain ⟨ca₁, ⟨hc1ca, ha1ca⟩, _⟩ := hP.unique_join c₁ a₁ hac₁.symm
  obtain ⟨ca₂, ⟨hc2ca, ha2ca⟩, _⟩ := hP.unique_join c₂ a₂ hac₂.symm
  have habNe : ab₁ ≠ ab₂ := side_lines_ne ha hb hlab ha1la ha2la hb1lb hb2lb ha1ab hb1ab ha2ab hb2ab
  have hbcNe : bc₁ ≠ bc₂ := side_lines_ne hb hc hlbc hb1lb hb2lb hc1lc hc2lc hb1bc hc1bc hb2bc hc2bc
  have hcaNe : ca₁ ≠ ca₂ := side_lines_ne hc ha hlac.symm hc1lc hc2lc ha1la ha2la hc1ca ha1ca hc2ca ha2ca
  obtain ⟨p, ⟨hp1, hp2⟩, _⟩ := hP.unique_meet ab₁ ab₂ habNe
  obtain ⟨q, ⟨hq1, hq2⟩, _⟩ := hP.unique_meet bc₁ bc₂ hbcNe
  obtain ⟨r, ⟨hr1, hr2⟩, _⟩ := hP.unique_meet ca₁ ca₂ hcaNe
  refine ⟨p, q, r, ⟨ab₁, ab₂, habNe, ha1ab, hb1ab, ha2ab, hb2ab, hp1, hp2⟩,
    ⟨bc₁, bc₂, hbcNe, hb1bc, hc1bc, hb2bc, hc2bc, hq1, hq2⟩,
    ⟨ca₁, ca₂, hcaNe, hc1ca, ha1ca, hc2ca, ha2ca, hr1, hr2⟩, ?_⟩
  cases classifyCenter o a₁ a₂ b₁ b₂ c₁ c₂ with
  | eqA1 h =>
    exact collinear_of_center_eq_first h hab₁ hac₁.symm habNe hcaNe holb hb1lb hb2lb holc hc1lc hc2lc
      ha1ab hb1ab hb2ab hp1 hp2 hq2 hc1ca ha1ca hc2ca hr1 hr2 hb2bc hc2bc
  | eqA2 h =>
    exact collinear_of_center_eq_first h hab₂ hac₂.symm habNe.symm hcaNe.symm holb hb2lb hb1lb holc hc2lc hc1lc
      ha2ab hb2ab hb1ab hp2 hp1 hq1 hc2ca ha2ca hc1ca hr2 hr1 hb1bc hc1bc
  | eqB1 h =>
    exact collinear_cycle_bca <| collinear_of_center_eq_first h hbc₁ hab₁ hbcNe habNe holc hc1lc hc2lc hola ha1la ha2la
      hb1bc hc1bc hc2bc hq1 hq2 hr2 ha1ab hb1ab ha2ab hp1 hp2 hc2ca ha2ca
  | eqB2 h =>
    exact collinear_cycle_bca <| collinear_of_center_eq_first h hbc₂ hab₂ hbcNe.symm habNe.symm holc hc2lc hc1lc hola ha2la ha1la
      hb2bc hc2bc hc1bc hq2 hq1 hr1 ha2ab hb2ab ha1ab hp2 hp1 hc1ca ha1ca
  | eqC1 h =>
    exact collinear_cycle_cab <| collinear_of_center_eq_first h hac₁.symm hbc₁ hcaNe hbcNe hola ha1la ha2la holb hb1lb hb2lb
      hc1ca ha1ca ha2ca hr1 hr2 hp2 hb1bc hc1bc hb2bc hq1 hq2 ha2ab hb2ab
  | eqC2 h =>
    exact collinear_cycle_cab <| collinear_of_center_eq_first h hac₂.symm hbc₂ hcaNe.symm hbcNe.symm hola ha2la ha1la holb hb2lb hb1lb
      hc2ca ha2ca ha1ca hr2 hr1 hp1 hb2bc hc2bc hb1bc hq2 hq1 ha1ab hb1ab
  | generic hoa1 hoa2 hob1 hob2 hoc1 hoc2 =>
    exact desargues_generic hab₁ hac₁ hbc₁ ha hb hc hlab hlac hlbc habNe hbcNe hcaNe
      hoa1 hoa2 hob1 hob2 hoc1 hoc2 hola ha1la ha2la holb hb1lb hb2lb holc hc1lc hc2lc
      ha1ab hb1ab ha2ab hb2ab hb1bc hc1bc hb2bc hc2bc hc1ca ha1ca hc2ca ha2ca
      hp1 hp2 hq1 hq2 hr1 hr2

end Proofs.Projective
