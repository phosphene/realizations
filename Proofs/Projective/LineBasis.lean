import Proofs.Projective.Plane

/-!
# Proofs.Projective.LineBasis (Layer 3 — Constructive Collinearity & 2-Point Line Bases)
-/

namespace Proofs.Projective

open Realizations Realizations.ProjectivePlane Theory.Incidence
open Proofs.Algebra Proofs.Algebra.LawfulField Proofs.Canonical

variable {F : Type} [ComputableField F] [LawfulField F]

theorem scalePoint_scalePoint (p : PointCoordinates F) (s t : F) :
    scalePoint (scalePoint p s) t = scalePoint p (t * s) := by
  apply PointCoordinates.ext <;> dsimp only [scalePoint] <;> exact (LawfulField.mul_assoc _ _ _).symm

theorem scalePoint_one (p : PointCoordinates F) : scalePoint p 1 = p := by
  apply PointCoordinates.ext <;> dsimp only [scalePoint] <;> exact one_mul _

theorem scalePoint_addPoints (p q : PointCoordinates F) (s : F) :
    scalePoint (addPoints p q) s = addPoints (scalePoint p s) (scalePoint q s) := by
  apply PointCoordinates.ext <;> dsimp only [scalePoint, addPoints] <;> exact LawfulField.left_distrib _ _ _

theorem exteriorBracket_subtract_3 (u v w₁ w₂ : PointCoordinates F) :
    exteriorBracket u v (subtractPoints w₁ w₂) = exteriorBracket u v w₁ - exteriorBracket u v w₂ :=
  incidencePairing_subtract w₁ w₂ (join u v)

/-- Constructive converse: vanishing `exteriorBracket` implies collinearity (even if `a = b`). -/
theorem collinear_of_exteriorBracket_eq_zero {a b c : HomogeneousPoint F}
    (hZero : exteriorBracket a.val b.val c.val = 0) :
    @collinear (HomogeneousPoint F) (HomogeneousLine F) _ a b c := by
  if hab : a = b then
    subst hab
    if hac : a = c then
      subst hac
      if hx : a.val.x = 0 then
        let alt : HomogeneousPoint F := ⟨⟨1, 0, 0⟩, by simp [isCanonicalPoint]⟩
        have hne : a ≠ alt := fun h => LawfulField.one_ne_zero ((congrArg (·.val.x) h).symm.trans hx)
        rcases instProjectivePlane.unique_join a alt hne with ⟨l, ⟨ha, _⟩, _⟩
        exact ⟨l, ha, ha, ha⟩
      else
        let alt : HomogeneousPoint F := ⟨⟨0, 1, 0⟩, by simp [isCanonicalPoint]⟩
        have hne : a ≠ alt := fun h => hx (congrArg (·.val.x) h)
        rcases instProjectivePlane.unique_join a alt hne with ⟨l, ⟨ha, _⟩, _⟩
        exact ⟨l, ha, ha, ha⟩
    else
      rcases instProjectivePlane.unique_join a c hac with ⟨l, ⟨ha, hc⟩, _⟩
      exact ⟨l, ha, ha, hc⟩
  else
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
    exact ⟨l, hToInc a.val (exteriorBracket_self13 a.val b.val),
              hToInc b.val (exteriorBracket_self23 b.val a.val), hToInc c.val hZero⟩

/-- Given three distinct points `o, u, v` on a line `l` and any point `w ∉ l`, expresses
    `o.val = scalePoint u.val α - scalePoint v.val β` with non-zero scalars `α, β`. -/
theorem ray_difference_of_collinear {o u v w : HomogeneousPoint F} {l : HomogeneousLine F}
    (hou : o ≠ u) (hov : o ≠ v) (huv : u ≠ v)
    (ho : instProjectivePlane.incident o l) (hu : instProjectivePlane.incident u l)
    (hv : instProjectivePlane.incident v l) (hw : ¬ instProjectivePlane.incident w l) :
    ∃ α β : F, α ≠ 0 ∧ β ≠ 0 ∧ o.val = subtractPoints (scalePoint u.val α) (scalePoint v.val β) := by
  have notCol : ∀ (x y : HomogeneousPoint F), x ≠ y →
      instProjectivePlane.incident x l → instProjectivePlane.incident y l →
      ¬ @collinear (HomogeneousPoint F) (HomogeneousLine F) _ x y w := by
    rintro x y hxy hx hy ⟨k, hxk, hyk, hwk⟩
    rcases instProjectivePlane.unique_join x y hxy with ⟨_, _, hUniq⟩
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

end Proofs.Projective
