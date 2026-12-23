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
  obtain ⟨s, hs⟩ := proportional_of_join_eq_zero (canonical_ne_zero p) hZero
  exact hpq (HomogeneousPoint.eq_of_scale hs).symm

/-- Single-responsibility uniqueness bridge for canonical point representatives. -/
theorem eq_canonicalPoint_of_join_eq_zero {q : HomogeneousPoint F}
    {p : PointCoordinates F} (hp : p ≠ ⟨0, 0, 0⟩)
    (h : join p q.val = ⟨0, 0, 0⟩) : q = canonicalPoint p hp := by
  obtain ⟨_, hEq⟩ := canonicalPoint_spec p hp
  obtain ⟨t, ht⟩ := proportional_of_join_eq_zero hp h
  exact HomogeneousPoint.eq_of_scale <|
    (ht.trans (congrArg (scalePoint · t) hEq)).trans (scalePoint_scalePoint _ _ _)

/-- Single-responsibility uniqueness bridge for canonical line representatives via duality. -/
theorem eq_canonicalLine_of_meet_eq_zero {m : HomogeneousLine F}
    {l : LineCoordinates F} (hl : l ≠ ⟨0, 0, 0⟩)
    (h : meet l m.val = ⟨0, 0, 0⟩) : m = canonicalLine l hl :=
  eq_dualHomogeneousPoint_of_dual_eq <|
    eq_canonicalPoint_of_join_eq_zero (dualLine_ne_zero hl)
      (join_dualLine_eq_zero_of_meet_eq_zero h)

/-- First-class computable projective join line (`0 Classical.choice`). -/
@[expose] def joinLine (p q : HomogeneousPoint F) (hpq : p ≠ q) : HomogeneousLine F :=
  canonicalLine (join p.val q.val) (join_ne_zero_of_ne hpq)

@[simp] theorem left_incident_joinLine (p q : HomogeneousPoint F) (hpq : p ≠ q) :
    Incident p (joinLine p q hpq) :=
  (incident_canonicalLine_iff (join_ne_zero_of_ne hpq)).mpr (exteriorBracket_self13 p.val q.val)

@[simp] theorem right_incident_joinLine (p q : HomogeneousPoint F) (hpq : p ≠ q) :
    Incident q (joinLine p q hpq) :=
  (incident_canonicalLine_iff (join_ne_zero_of_ne hpq)).mpr (exteriorBracket_self23 q.val p.val)

/-- First-class computable projective meet point (`0 Classical.choice`). -/
@[expose] def meetPoint (l m : HomogeneousLine F) (hlm : l ≠ m) : HomogeneousPoint F :=
  dualHomogeneousLine (joinLine (dualHomogeneousLine l) (dualHomogeneousLine m)
    (dualHomogeneousLine_ne hlm))

@[simp] theorem left_incident_meetPoint (l m : HomogeneousLine F) (hlm : l ≠ m) :
    Incident (meetPoint l m hlm) l :=
  (incident_dual_iff (meetPoint l m hlm) l).mp
    (left_incident_joinLine (dualHomogeneousLine l) (dualHomogeneousLine m) (dualHomogeneousLine_ne hlm))

@[simp] theorem right_incident_meetPoint (l m : HomogeneousLine F) (hlm : l ≠ m) :
    Incident (meetPoint l m hlm) m :=
  (incident_dual_iff (meetPoint l m hlm) m).mp
    (right_incident_joinLine (dualHomogeneousLine l) (dualHomogeneousLine m) (dualHomogeneousLine_ne hlm))

/-- **Universal Layer 1c ↔ Sub-Layer P2 Join Parity** over EVERY `[LawfulField F]`. -/
theorem canonicalJoin_eq_some_joinLine (p q : HomogeneousPoint F) (hpq : p ≠ q) :
    canonicalJoin p.val q.val = some (joinLine p q hpq).val :=
  normalizeLine_eq_some_canonicalLine (join_ne_zero_of_ne hpq)

/-- **Universal Layer 1c ↔ Sub-Layer P2 Meet Parity** over EVERY `[LawfulField F]`. -/
theorem canonicalMeet_eq_some_meetPoint (l m : HomogeneousLine F) (hlm : l ≠ m) :
    canonicalMeet l.val m.val = some (meetPoint l m hlm).val :=
  normalize_eq_some_canonicalPoint
    (dualLine_ne_zero (join_ne_zero_of_ne (dualHomogeneousLine_ne hlm)))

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
