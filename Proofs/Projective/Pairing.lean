module

public import Realizations.Canonical
public import Proofs.Algebra.LawfulField
import Proofs.Algebra.FieldLemmas

@[expose] public section

/-!
# Proofs.Projective.Pairing (Layer 3 — Representative Algebra & Natural Duality Pairing)

Sub-Layer P1 purely constructive (`0 Classical.choice`) operations on homogeneous coordinate
representatives (`PointCoordinates F`, `LineCoordinates F`), metric-free duality pairing
`incidencePairing`, duality transport bridges, and strictly reducing `@[simp]` normal forms.
-/

namespace Proofs.Projective

open Realizations Realizations.ProjectivePlane Proofs.Algebra Proofs.Algebra.LawfulField

variable {F : Type} [ComputableField F]

/-- Scale a homogeneous point coordinate representative by scalar `s`. -/
def scalePoint (p : PointCoordinates F) (s : F) : PointCoordinates F :=
  ⟨s * p.x, s * p.y, s * p.z⟩

/-- Componentwise sum of two homogeneous point coordinate representatives in `F³`. -/
def addPoints (p q : PointCoordinates F) : PointCoordinates F :=
  ⟨p.x + q.x, p.y + q.y, p.z + q.z⟩

/-- Componentwise difference of two homogeneous point coordinate representatives in `F³`. -/
def subtractPoints (p q : PointCoordinates F) : PointCoordinates F :=
  ⟨p.x - q.x, p.y - q.y, p.z - q.z⟩

/-- Natural, metric-free duality pairing `⟨p, l⟩ = l.a * p.x + l.b * p.y + l.c * p.z`. -/
def incidencePairing (p : PointCoordinates F) (l : LineCoordinates F) : F :=
  l.a * p.x + l.b * p.y + l.c * p.z

omit [ComputableField F] in
theorem PointCoordinates.ext {p q : PointCoordinates F}
    (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p; cases q; cases hx; cases hy; cases hz; rfl

omit [ComputableField F] in
theorem LineCoordinates.ext {l m : LineCoordinates F}
    (ha : l.a = m.a) (hb : l.b = m.b) (hc : l.c = m.c) : l = m := by
  cases l; cases m; cases ha; cases hb; cases hc; rfl

theorem incidentBool_eq_true_iff (p : PointCoordinates F) (l : LineCoordinates F) :
    incidentBool p l = true ↔ incidencePairing p l = 0 := beq_iff_eq

omit [ComputableField F] in
@[simp] theorem dualPoint_dualLine (l : LineCoordinates F) : dualPoint (dualLine l) = l := rfl

omit [ComputableField F] in
@[simp] theorem dualLine_dualPoint (p : PointCoordinates F) : dualLine (dualPoint p) = p := rfl

@[simp] theorem dualLine_eq_zero_iff (l : LineCoordinates F) :
    dualLine l = ⟨0, 0, 0⟩ ↔ l = ⟨0, 0, 0⟩ :=
  ⟨fun h => LineCoordinates.ext (congrArg PointCoordinates.x h)
    (congrArg PointCoordinates.y h) (congrArg PointCoordinates.z h), fun h => h ▸ rfl⟩

@[simp] theorem dualPoint_eq_zero_iff (p : PointCoordinates F) :
    dualPoint p = ⟨0, 0, 0⟩ ↔ p = ⟨0, 0, 0⟩ :=
  ⟨fun h => PointCoordinates.ext (congrArg LineCoordinates.a h)
    (congrArg LineCoordinates.b h) (congrArg LineCoordinates.c h), fun h => h ▸ rfl⟩

theorem dualLine_ne_zero {l : LineCoordinates F} (hl : l ≠ ⟨0, 0, 0⟩) :
    dualLine l ≠ ⟨0, 0, 0⟩ := mt (dualLine_eq_zero_iff l).mp hl

omit [ComputableField F] in
theorem eq_dualPoint_of_dualLine_eq {l : LineCoordinates F} {p : PointCoordinates F}
    (h : dualLine l = p) : l = dualPoint p :=
  (dualPoint_dualLine l).symm.trans (congrArg dualPoint h)

theorem join_dualLine_eq_zero_of_meet_eq_zero {l m : LineCoordinates F}
    (h : meet l m = ⟨0, 0, 0⟩) : join (dualLine l) (dualLine m) = ⟨0, 0, 0⟩ :=
  (dualPoint_eq_zero_iff (meet l m)).mpr h

section Laws

variable [LawfulField F]

@[simp] theorem scalePoint_zero (p : PointCoordinates F) : scalePoint p 0 = ⟨0, 0, 0⟩ := by
  apply PointCoordinates.ext <;> exact zero_mul _

@[simp] theorem scalePoint_one (p : PointCoordinates F) : scalePoint p 1 = p := by
  apply PointCoordinates.ext <;> exact one_mul _

@[simp] theorem scalePoint_scalePoint (p : PointCoordinates F) (s t : F) :
    scalePoint (scalePoint p s) t = scalePoint p (t * s) := by
  apply PointCoordinates.ext <;> exact (LawfulField.mul_assoc _ _ _).symm

@[simp] theorem addPoints_zero_left (p : PointCoordinates F) : addPoints ⟨0, 0, 0⟩ p = p := by
  apply PointCoordinates.ext <;> exact zero_add _

@[simp] theorem subtractPoints_self (p : PointCoordinates F) : subtractPoints p p = ⟨0, 0, 0⟩ := by
  apply PointCoordinates.ext <;> exact sub_self _

theorem eq_of_subtractPoints_eq_zero {u v : PointCoordinates F}
    (h : subtractPoints u v = ⟨0, 0, 0⟩) : u = v :=
  PointCoordinates.ext
    (eq_of_sub_eq_zero (congrArg PointCoordinates.x h))
    (eq_of_sub_eq_zero (congrArg PointCoordinates.y h))
    (eq_of_sub_eq_zero (congrArg PointCoordinates.z h))

theorem add_sub_add_eq (a b c d : F) : (a - b) + (c - d) = (a + c) - (b + d) := by
  rw [LawfulField.sub_eq_add_neg, LawfulField.sub_eq_add_neg, LawfulField.sub_eq_add_neg, neg_add]; ac_rfl

theorem incidencePairing_add (u v : PointCoordinates F) (l : LineCoordinates F) :
    incidencePairing (addPoints u v) l = incidencePairing u l + incidencePairing v l := by
  unfold incidencePairing addPoints
  rw [LawfulField.left_distrib, LawfulField.left_distrib, LawfulField.left_distrib]; ac_rfl

theorem incidencePairing_subtract (u v : PointCoordinates F) (l : LineCoordinates F) :
    incidencePairing (subtractPoints u v) l = incidencePairing u l - incidencePairing v l := by
  unfold incidencePairing subtractPoints
  rw [mul_sub, mul_sub, mul_sub, add_sub_add_eq, add_sub_add_eq]

theorem incidencePairing_scale (u : PointCoordinates F) (s : F) (l : LineCoordinates F) :
    incidencePairing (scalePoint u s) l = s * incidencePairing u l := by
  unfold incidencePairing scalePoint
  rw [LawfulField.left_distrib, LawfulField.left_distrib]
  have h1 : l.a * (s * u.x) = s * (l.a * u.x) := by ac_rfl
  have h2 : l.b * (s * u.y) = s * (l.b * u.y) := by ac_rfl
  have h3 : l.c * (s * u.z) = s * (l.c * u.z) := by ac_rfl
  rw [h1, h2, h3]

@[simp] theorem incidencePairing_zero_left (l : LineCoordinates F) :
    incidencePairing ⟨0, 0, 0⟩ l = 0 := by unfold incidencePairing; simp

theorem incidencePairing_dual (p : PointCoordinates F) (l : LineCoordinates F) :
    incidencePairing (dualLine l) (dualPoint p) = incidencePairing p l := by
  unfold incidencePairing dualLine dualPoint
  rw [LawfulField.mul_comm p.x l.a, LawfulField.mul_comm p.y l.b, LawfulField.mul_comm p.z l.c]

theorem incidencePairing_scale_dual (p q : PointCoordinates F) (s : F) :
    incidencePairing p (dualPoint (scalePoint q s)) = s * incidencePairing p (dualPoint q) := by
  rw [← incidencePairing_dual p (dualPoint (scalePoint q s)), dualLine_dualPoint, incidencePairing_scale]
  exact congrArg (s * ·) (incidencePairing_dual p (dualPoint q))

end Laws

end Proofs.Projective
