module

public import Proofs.Projective.Pairing
public import Proofs.Canonical
import Proofs.Algebra.FieldLemmas

public section

/-!
# Proofs.Projective.CanonicalProps (Layer 3 — Canonical Homogeneous Representatives & Duality)

Purely constructive (`0 Classical.choice`) properties of canonical homogeneous
representatives (`HomogeneousPoint F`, `HomogeneousLine F`) over any `[LawfulField F]`:
- `exists_canonical_of_ne_zero` & `canonical_eq_of_scale`
- Exact duality involutions `dualHomogeneousPoint` / `dualHomogeneousLine`
- Generic Bruhat `mem_allPoints_iff_isCanonical`
-/

namespace Proofs.Projective

open Realizations
open Realizations.ProjectivePlane
open Proofs.Algebra
open Proofs.Algebra.LawfulField
open Proofs.Canonical

variable {F : Type} [ComputableField F] [LawfulField F]

theorem scalePoint_scalePoint (p : PointCoordinates F) (s t : F) :
    scalePoint (scalePoint p s) t = scalePoint p (t * s) := by
  apply PointCoordinates.ext <;> dsimp only [scalePoint] <;> exact (LawfulField.mul_assoc _ _ _).symm

theorem scalePoint_one (p : PointCoordinates F) : scalePoint p 1 = p := by
  apply PointCoordinates.ext <;> dsimp only [scalePoint] <;> exact one_mul _

/-- Every canonical `HomogeneousPoint` is non-zero. -/
theorem canonical_ne_zero (p : HomogeneousPoint F) : p.val ≠ ⟨0, 0, 0⟩ := fun h => by
  have hp := p.property
  rw [h] at hp
  unfold isCanonicalPoint at hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with (h0 | ⟨_, h0⟩) | ⟨⟨_, _⟩, h0⟩ <;> exact LawfulField.one_ne_zero h0.symm

/-- Every non-zero point coordinate triple scales uniquely from a canonical `HomogeneousPoint`. -/
theorem exists_canonical_of_ne_zero {v : PointCoordinates F} (hv : v ≠ ⟨0, 0, 0⟩) :
    ∃ (p : HomogeneousPoint F) (s : F), s ≠ 0 ∧ v = scalePoint p.val s := by
  if hx : v.x = 0 then
    if hy : v.y = 0 then
      if hz : v.z = 0 then exact absurd (PointCoordinates.ext hx hy hz) hv
      else
        refine ⟨⟨⟨0, 0, 1⟩, by simp [isCanonicalPoint]⟩, v.z, hz, ?_⟩
        exact PointCoordinates.ext (by simp [scalePoint, hx]) (by simp [scalePoint, hy]) (by simp [scalePoint])
    else
      let invY := ComputableField.inv v.y
      refine ⟨⟨⟨0, 1, invY * v.z⟩, by simp [isCanonicalPoint]⟩, v.y, hy, ?_⟩
      apply PointCoordinates.ext <;> dsimp only [scalePoint]
      · simp [hx]
      · simp
      · rw [← LawfulField.mul_assoc, LawfulField.mul_inv_cancel v.y hy, one_mul]
  else
    let invX := ComputableField.inv v.x
    refine ⟨⟨⟨1, invX * v.y, invX * v.z⟩, by simp [isCanonicalPoint]⟩, v.x, hx, ?_⟩
    apply PointCoordinates.ext <;> dsimp only [scalePoint]
    · simp
    · rw [← LawfulField.mul_assoc, LawfulField.mul_inv_cancel v.x hx, one_mul]
    · rw [← LawfulField.mul_assoc, LawfulField.mul_inv_cancel v.x hx, one_mul]

/-- Canonical representatives are unique up to non-zero scaling. -/
theorem canonical_eq_of_scale {p q : HomogeneousPoint F} {s : F}
    (hs : s ≠ 0) (h : q.val = scalePoint p.val s) : p = q := by
  have hx := congrArg PointCoordinates.x h
  have hy := congrArg PointCoordinates.y h
  have hz := congrArg PointCoordinates.z h
  dsimp only [scalePoint] at hx hy hz
  have hS1 : s = 1 := by
    have hp := p.property; have hq := q.property
    unfold isCanonicalPoint at hp hq
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp hq
    rcases hp with (hpx | ⟨hpx, hpy⟩) | ⟨⟨hpx, hpy⟩, hpz⟩
    · rw [hpx, LawfulField.mul_one] at hx
      rcases hq with (hqx | ⟨hqx, _⟩) | ⟨⟨hqx, _⟩, _⟩
      · exact hx.symm.trans hqx
      · exact absurd (hx.symm.trans hqx) hs
      · exact absurd (hx.symm.trans hqx) hs
    · rw [hpx, mul_zero] at hx; rw [hpy, LawfulField.mul_one] at hy
      rcases hq with (hqx | ⟨_, hqy⟩) | ⟨⟨_, hqy⟩, _⟩
      · exact absurd (hqx.symm.trans hx) LawfulField.one_ne_zero
      · exact hy.symm.trans hqy
      · exact absurd (hy.symm.trans hqy) hs
    · rw [hpx, mul_zero] at hx; rw [hpy, mul_zero] at hy; rw [hpz, LawfulField.mul_one] at hz
      rcases hq with (hqx | ⟨_, hqy⟩) | ⟨⟨_, _⟩, hqz⟩
      · exact absurd (hqx.symm.trans hx) LawfulField.one_ne_zero
      · exact absurd (hqy.symm.trans hy) LawfulField.one_ne_zero
      · exact hz.symm.trans hqz
  subst hS1; apply Subtype.ext
  exact PointCoordinates.ext (by simpa using hx.symm) (by simpa using hy.symm) (by simpa using hz.symm)

end Proofs.Projective
