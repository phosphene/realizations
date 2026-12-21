module

public import Proofs.Projective.Exterior
public import Proofs.Projective.CanonicalProps
import Proofs.Algebra.FieldLemmas
import Proofs.Projective.Contraction

public section

/-!
# Proofs.Projective.Syzygy (Layer 3 — Proportionality & Grassmann–Plücker Syzygy)

Purely constructive (`0 Classical.choice`) proportionality and 4-point syzygy theorems:
- `proportional_of_join_eq_zero` & `join_ne_zero_of_ne`
- `grassmann_plucker_syzygy`: unconditional 4-point projective Cramer syzygy
-/

namespace Proofs.Projective

open Realizations
open Realizations.ProjectivePlane
open Proofs.Algebra
open Proofs.Algebra.LawfulField
open Proofs.Canonical

variable {F : Type} [ComputableField F] [LawfulField F]

/-- If `u ≠ 0` and `join u v = 0`, then `v` is a scalar multiple of `u` (constructive). -/
theorem proportional_of_join_eq_zero {u v : PointCoordinates F}
    (hu : u ≠ ⟨0, 0, 0⟩) (hJoin : join u v = ⟨0, 0, 0⟩) :
    ∃ s : F, v = scalePoint u s := by
  have hyz : u.y * v.z = u.z * v.y := eq_of_sub_eq_zero (congrArg LineCoordinates.a hJoin)
  have hzx : u.z * v.x = u.x * v.z := eq_of_sub_eq_zero (congrArg LineCoordinates.b hJoin)
  have hxy : u.x * v.y = u.y * v.x := eq_of_sub_eq_zero (congrArg LineCoordinates.c hJoin)
  if hx : u.x = 0 then
    if hy : u.y = 0 then
      if hz : u.z = 0 then exact absurd (PointCoordinates.ext hx hy hz) hu
      else
        refine ⟨v.z * ComputableField.inv u.z, ?_⟩
        have hvx : v.x = 0 := (mul_eq_zero (by rw [hx, zero_mul] at hzx; exact hzx)).resolve_left hz
        have hvy : v.y = 0 := (mul_eq_zero (by rw [hy, zero_mul] at hyz; exact hyz.symm)).resolve_left hz
        apply PointCoordinates.ext <;> dsimp only [scalePoint]
        · simp [hx, hvx]
        · simp [hy, hvy]
        · rw [LawfulField.mul_assoc, inv_mul_cancel hz, LawfulField.mul_one]
    else
      refine ⟨v.y * ComputableField.inv u.y, ?_⟩
      have hvx : v.x = 0 := (mul_eq_zero (by rw [hx, zero_mul] at hxy; exact hxy.symm)).resolve_left hy
      apply PointCoordinates.ext <;> dsimp only [scalePoint]
      · simp [hx, hvx]
      · rw [LawfulField.mul_assoc, inv_mul_cancel hy, LawfulField.mul_one]
      · have h1 : v.y * ComputableField.inv u.y * u.z = (u.z * v.y) * ComputableField.inv u.y := by ac_rfl
        rw [h1, ← hyz, LawfulField.mul_comm u.y v.z, LawfulField.mul_assoc,
            LawfulField.mul_inv_cancel u.y hy, LawfulField.mul_one]
  else
    refine ⟨v.x * ComputableField.inv u.x, ?_⟩
    apply PointCoordinates.ext <;> dsimp only [scalePoint]
    · rw [LawfulField.mul_assoc, inv_mul_cancel hx, LawfulField.mul_one]
    · have h1 : v.x * ComputableField.inv u.x * u.y = (u.y * v.x) * ComputableField.inv u.x := by ac_rfl
      rw [h1, ← hxy, LawfulField.mul_comm u.x v.y, LawfulField.mul_assoc,
          LawfulField.mul_inv_cancel u.x hx, LawfulField.mul_one]
    · have h1 : v.x * ComputableField.inv u.x * u.z = (u.z * v.x) * ComputableField.inv u.x := by ac_rfl
      rw [h1, hzx, LawfulField.mul_comm u.x v.z, LawfulField.mul_assoc,
          LawfulField.mul_inv_cancel u.x hx, LawfulField.mul_one]

/-- Distinct canonical `HomogeneousPoint`s always have a non-zero exterior join. -/
theorem join_ne_zero_of_ne {p q : HomogeneousPoint F} (hpq : p ≠ q) :
    join p.val q.val ≠ ⟨0, 0, 0⟩ := fun hZero => by
  rcases proportional_of_join_eq_zero (canonical_ne_zero p) hZero with ⟨s, hs⟩
  if hs0 : s = 0 then
    rw [hs0] at hs
    exact canonical_ne_zero q (hs.trans (PointCoordinates.ext (zero_mul _) (zero_mul _) (zero_mul _)))
  else exact hpq (canonical_eq_of_scale hs0 hs)

/-- **Unconditional 4-Point Grassmann–Plücker Syzygy** (zero `Classical.choice`):
    `[u, v, w] • d = [d, v, w] • u + [u, d, w] • v + [u, v, d] • w`. -/
theorem grassmann_plucker_syzygy (u v w d : PointCoordinates F) :
    scalePoint d (exteriorBracket u v w) =
      addPoints (scalePoint u (exteriorBracket d v w))
        (addPoints (scalePoint v (exteriorBracket u d w))
                   (scalePoint w (exteriorBracket u v d))) := by
  have hSum := meet_skew (join u v) (join w d)
  rw [grassmann_contraction u v (join w d), grassmann_contraction w d (join u v)] at hSum
  have hwdu : incidencePairing u (join w d) = -(exteriorBracket u d w) := by
    change exteriorBracket w d u = _; rw [exteriorBracket_cyclic, exteriorBracket_cyclic, exteriorBracket_swap12, exteriorBracket_cyclic]
  have hwdv : incidencePairing v (join w d) = exteriorBracket d v w := by
    change exteriorBracket w d v = _; rw [exteriorBracket_cyclic]
  have coord : ∀ a b c e : F, (-(c) + -b) + (e + -a) = 0 → e = b + (c + a) := fun a b c e h =>
    eq_of_sub_eq_zero (by
      rw [LawfulField.sub_eq_add_neg, neg_add, neg_add]
      have : e + (-b + (-c + -a)) = (-c + -b) + (e + -a) := by ac_rfl
      rw [this, h])
  apply PointCoordinates.ext <;> dsimp only [addPoints, scalePoint]
  · exact coord _ _ _ _ (by
      have hx := congrArg PointCoordinates.x hSum; dsimp only [addPoints, subtractPoints, scalePoint] at hx
      rw [hwdu, hwdv, neg_mul] at hx; simp only [LawfulField.sub_eq_add_neg] at hx; exact hx)
  · exact coord _ _ _ _ (by
      have hy := congrArg PointCoordinates.y hSum; dsimp only [addPoints, subtractPoints, scalePoint] at hy
      rw [hwdu, hwdv, neg_mul] at hy; simp only [LawfulField.sub_eq_add_neg] at hy; exact hy)
  · exact coord _ _ _ _ (by
      have hz := congrArg PointCoordinates.z hSum; dsimp only [addPoints, subtractPoints, scalePoint] at hz
      rw [hwdu, hwdv, neg_mul] at hz; simp only [LawfulField.sub_eq_add_neg] at hz; exact hz)

end Proofs.Projective
