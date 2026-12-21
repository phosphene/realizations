import Proofs.Projective.DesarguesHelpers

/-!
# Proofs.Projective.DesarguesDegenerate (Layer 3 — Degenerate Center Case for Desargues)

Handles the constructive case of Desargues's theorem where the center of perspectivity `o`
coincides with one of the six triangle vertices (`o = a₁`, etc.): the corresponding side
intersections collapse directly onto the opposite side line.
-/

namespace Proofs.Projective

open Realizations Theory.Incidence Proofs.Algebra Proofs.Canonical

variable {F : Type} [ComputableField F] [LawfulField F]

/-- When the perspectivity center `o` coincides with vertex `a₁`, the three side meets
    `(p, q, r)` are immediately collinear on the opposite side `bc₂`. -/
theorem collinear_of_center_eq_first
    {a₁ b₁ c₁ b₂ c₂ o p q r : HomogeneousPoint F}
    {lb lc ab₁ ab₂ bc₂ ca₁ ca₂ : HomogeneousLine F}
    (ho : o = a₁) (hab₁ : a₁ ≠ b₁) (hca₁ : c₁ ≠ a₁)
    (hab : ab₁ ≠ ab₂) (hca : ca₁ ≠ ca₂)
    (hob : instProjectivePlane.incident o lb) (hb1 : instProjectivePlane.incident b₁ lb)
    (hb2 : instProjectivePlane.incident b₂ lb)
    (hoc : instProjectivePlane.incident o lc) (hc1 : instProjectivePlane.incident c₁ lc)
    (hc2 : instProjectivePlane.incident c₂ lc)
    (ha1ab : instProjectivePlane.incident a₁ ab₁) (hb1ab : instProjectivePlane.incident b₁ ab₁)
    (hb2ab : instProjectivePlane.incident b₂ ab₂) (hp1 : instProjectivePlane.incident p ab₁)
    (hp2 : instProjectivePlane.incident p ab₂) (hq2 : instProjectivePlane.incident q bc₂)
    (hc1ca : instProjectivePlane.incident c₁ ca₁) (ha1ca : instProjectivePlane.incident a₁ ca₁)
    (hc2ca : instProjectivePlane.incident c₂ ca₂) (hr1 : instProjectivePlane.incident r ca₁)
    (hr2 : instProjectivePlane.incident r ca₂)
    (hb2bc : instProjectivePlane.incident b₂ bc₂) (hc2bc : instProjectivePlane.incident c₂ bc₂) :
    @collinear (HomogeneousPoint F) (HomogeneousLine F) _ p q r := by
  subst ho
  rcases instProjectivePlane.unique_join o b₁ hab₁ with ⟨_, _, hUb⟩
  have hEqB : ab₁ = lb := (hUb ab₁ ⟨ha1ab, hb1ab⟩).trans (hUb lb ⟨hob, hb1⟩).symm
  rcases instProjectivePlane.unique_meet ab₁ ab₂ hab with ⟨_, _, hMp⟩
  have hp : p = b₂ := (hMp p ⟨hp1, hp2⟩).trans (hMp b₂ ⟨hEqB ▸ hb2, hb2ab⟩).symm
  rcases instProjectivePlane.unique_join c₁ o hca₁ with ⟨_, _, hUc⟩
  have hEqC : ca₁ = lc := (hUc ca₁ ⟨hc1ca, ha1ca⟩).trans (hUc lc ⟨hc1, hoc⟩).symm
  rcases instProjectivePlane.unique_meet ca₁ ca₂ hca with ⟨_, _, hMr⟩
  have hr : r = c₂ := (hMr r ⟨hr1, hr2⟩).trans (hMr c₂ ⟨hEqC ▸ hc2, hc2ca⟩).symm
  exact ⟨bc₂, hp ▸ hb2bc, hq2, hr ▸ hc2bc⟩

end Proofs.Projective
