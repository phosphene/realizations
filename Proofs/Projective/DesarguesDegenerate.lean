module

public import Theory.Incidence
public import Proofs.Algebra.LawfulField
public import Proofs.Canonical
import Proofs.Projective.Plane

public section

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
    (hob : (homogeneousIncidence F).incident o lb) (hb1 : (homogeneousIncidence F).incident b₁ lb)
    (hb2 : (homogeneousIncidence F).incident b₂ lb)
    (hoc : (homogeneousIncidence F).incident o lc) (hc1 : (homogeneousIncidence F).incident c₁ lc)
    (hc2 : (homogeneousIncidence F).incident c₂ lc)
    (ha1ab : (homogeneousIncidence F).incident a₁ ab₁) (hb1ab : (homogeneousIncidence F).incident b₁ ab₁)
    (hb2ab : (homogeneousIncidence F).incident b₂ ab₂) (hp1 : (homogeneousIncidence F).incident p ab₁)
    (hp2 : (homogeneousIncidence F).incident p ab₂) (hq2 : (homogeneousIncidence F).incident q bc₂)
    (hc1ca : (homogeneousIncidence F).incident c₁ ca₁) (ha1ca : (homogeneousIncidence F).incident a₁ ca₁)
    (hc2ca : (homogeneousIncidence F).incident c₂ ca₂) (hr1 : (homogeneousIncidence F).incident r ca₁)
    (hr2 : (homogeneousIncidence F).incident r ca₂)
    (hb2bc : (homogeneousIncidence F).incident b₂ bc₂) (hc2bc : (homogeneousIncidence F).incident c₂ bc₂) :
    (homogeneousIncidence F).collinear p q r := by
  subst ho
  have hP := homogeneousIncidence_isProjectivePlane (F := F)
  rcases hP.unique_join o b₁ hab₁ with ⟨_, _, hUb⟩
  have hEqB : ab₁ = lb := (hUb ab₁ ⟨ha1ab, hb1ab⟩).trans (hUb lb ⟨hob, hb1⟩).symm
  rcases hP.unique_meet ab₁ ab₂ hab with ⟨_, _, hMp⟩
  have hp : p = b₂ := (hMp p ⟨hp1, hp2⟩).trans (hMp b₂ ⟨hEqB ▸ hb2, hb2ab⟩).symm
  rcases hP.unique_join c₁ o hca₁ with ⟨_, _, hUc⟩
  have hEqC : ca₁ = lc := (hUc ca₁ ⟨hc1ca, ha1ca⟩).trans (hUc lc ⟨hc1, hoc⟩).symm
  rcases hP.unique_meet ca₁ ca₂ hca with ⟨_, _, hMr⟩
  have hr : r = c₂ := (hMr r ⟨hr1, hr2⟩).trans (hMr c₂ ⟨hEqC ▸ hc2, hc2ca⟩).symm
  exact ⟨bc₂, hp ▸ hb2bc, hq2, hr ▸ hc2bc⟩

end Proofs.Projective
