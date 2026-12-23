module

public import Theory.Incidence
public import Proofs.Projective.Pairing
public import Proofs.Canonical
import Proofs.Algebra.FieldLemmas
import Proofs.Projective.Exterior
import Proofs.Projective.CanonicalProps
import Proofs.Projective.Syzygy
import Proofs.Projective.Collinear
import Proofs.Projective.Plane

public section

/-!
# Proofs.Projective.LineBasis (Layer 3 — Constructive 2-Point Projective Line Bases)

Constructive (`0 Classical.choice`) 2-point coordinate decompositions along projective lines
used privately by `Desargues` and `Pappus`.
-/

namespace Proofs.Projective

open Realizations Realizations.ProjectivePlane Theory.Incidence
open Proofs.Algebra Proofs.Algebra.LawfulField Proofs.Canonical

variable {F : Type} [ComputableField F] [LawfulField F]

/-- Given three distinct points `o, u, v` on a line `l` and any point `w ∉ l`, expresses
    `o.val = scalePoint u.val α - scalePoint v.val β` with non-zero scalars `α, β`. -/
theorem ray_difference_of_collinear {o u v w : HomogeneousPoint F} {l : HomogeneousLine F}
    (hou : o ≠ u) (hov : o ≠ v) (huv : u ≠ v)
    (ho : (homogeneousIncidence F).incident o l)
    (hu : (homogeneousIncidence F).incident u l)
    (hv : (homogeneousIncidence F).incident v l)
    (hw : ¬ (homogeneousIncidence F).incident w l) :
    ∃ α β : F, α ≠ 0 ∧ β ≠ 0 ∧ o.val = subtractPoints (scalePoint u.val α) (scalePoint v.val β) := by
  have hP := homogeneousIncidence_isProjectivePlane (F := F)
  have notCol : ∀ (x y : HomogeneousPoint F), x ≠ y →
      (homogeneousIncidence F).incident x l → (homogeneousIncidence F).incident y l →
      ¬ (homogeneousIncidence F).collinear x y w := by
    rintro x y hxy hx hy ⟨k, hxk, hyk, hwk⟩
    rcases hP.unique_join x y hxy with ⟨_, _, hUniq⟩
    exact hw (((hUniq k ⟨hxk, hyk⟩).trans (hUniq l ⟨hx, hy⟩).symm) ▸ hwk)
  have hΔ : exteriorBracket u.val v.val w.val ≠ 0 :=
    exteriorBracket_ne_zero_of_not_collinear huv (notCol u v huv hu hv)
  have hA : exteriorBracket o.val v.val w.val ≠ 0 :=
    exteriorBracket_ne_zero_of_not_collinear hov (notCol o v hov ho hv)
  have hB : exteriorBracket u.val o.val w.val ≠ 0 :=
    exteriorBracket_ne_zero_of_not_collinear hou.symm (notCol u o hou.symm hu ho)
  have hZ : exteriorBracket u.val v.val o.val = 0 := exteriorBracket_eq_zero_of_incident hu hv ho
  have hSyz := congrArg (scalePoint · (ComputableField.inv (exteriorBracket u.val v.val w.val)))
    (grassmann_plucker_syzygy u.val v.val w.val o.val)
  let invΔ := ComputableField.inv (exteriorBracket u.val v.val w.val)
  refine ⟨invΔ * exteriorBracket o.val v.val w.val, -(invΔ * exteriorBracket u.val o.val w.val),
    mul_ne_zero (inv_ne_zero hΔ) hA, neg_ne_zero (mul_ne_zero (inv_ne_zero hΔ) hB), ?_⟩
  rw [scalePoint_scalePoint, inv_mul_cancel hΔ, scalePoint_one] at hSyz
  refine hSyz.trans ?_
  rw [hZ]; apply PointCoordinates.ext <;> dsimp only [invΔ, subtractPoints, scalePoint, addPoints] <;>
    simp only [zero_mul, LawfulField.add_zero, LawfulField.left_distrib, LawfulField.mul_assoc,
      LawfulField.sub_eq_add_neg, neg_mul, neg_neg]

theorem ray_diff_of_distinct_rays {o u v w : HomogeneousPoint F}
    {lu lw : HomogeneousLine F} (hou : o ≠ u) (hov : o ≠ v) (huv : u ≠ v)
    (how : o ≠ w) (hl : lu ≠ lw)
    (ho : (homogeneousIncidence F).incident o lu) (hu : (homogeneousIncidence F).incident u lu)
    (hv : (homogeneousIncidence F).incident v lu)
    (howl : (homogeneousIncidence F).incident o lw) (hw : (homogeneousIncidence F).incident w lw) :
    ∃ α β : F, α ≠ 0 ∧ β ≠ 0 ∧ o.val = subtractPoints (scalePoint u.val α) (scalePoint v.val β) :=
  ray_difference_of_collinear hou hov huv ho hu hv fun hwu => by
    rcases homogeneousIncidence_isProjectivePlane.unique_join o w how with ⟨_, _, hU⟩
    exact hl ((hU lu ⟨ho, hwu⟩).trans (hU lw ⟨howl, hw⟩).symm)

theorem line_coord_of_collinear {o u v w : HomogeneousPoint F} {l : HomogeneousLine F}
    (hou : o ≠ u) (hov : o ≠ v) (huv : u ≠ v)
    (ho : (homogeneousIncidence F).incident o l)
    (hu : (homogeneousIncidence F).incident u l)
    (hv : (homogeneousIncidence F).incident v l)
    (hw : ¬ (homogeneousIncidence F).incident w l) :
    ∃ s x : F, s ≠ 0 ∧ x ≠ 0 ∧ scalePoint v.val s = addPoints u.val (scalePoint o.val x) := by
  obtain ⟨α, β, hα, hβ, hEq⟩ := ray_difference_of_collinear hou hov huv ho hu hv hw
  let invα := ComputableField.inv α
  refine ⟨invα * β, -invα, mul_ne_zero (inv_ne_zero hα) hβ, neg_ne_zero (inv_ne_zero hα), ?_⟩
  have solve : ∀ a b c : F, c = α * a - β * b → invα * β * b = a + (-invα) * c := fun a b c hc => by
    have h1 := congrArg (invα * ·) hc
    rw [mul_sub, ← LawfulField.mul_assoc, inv_mul_cancel hα, one_mul, ← LawfulField.mul_assoc] at h1
    refine eq_of_sub_eq_zero ?_
    rw [neg_mul, h1]; simp only [LawfulField.sub_eq_add_neg, neg_add, neg_neg]
    have h2 : invα * β * b + (-a + (a + -(invα * β * b))) =
        (-a + a) + (invα * β * b + -(invα * β * b)) := by ac_rfl
    rw [h2, neg_add_cancel, LawfulField.add_neg_cancel, LawfulField.add_zero]
  exact PointCoordinates.ext (solve _ _ _ (congrArg PointCoordinates.x hEq))
    (solve _ _ _ (congrArg PointCoordinates.y hEq)) (solve _ _ _ (congrArg PointCoordinates.z hEq))

end Proofs.Projective
