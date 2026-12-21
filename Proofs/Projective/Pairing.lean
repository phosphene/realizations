module

public import Realizations.Canonical
public import Proofs.Algebra.LawfulField
import Proofs.Algebra.FieldLemmas

@[expose] public section

/-!
# Proofs.Projective.Pairing (Layer 3 — Representative Algebra & Natural Duality Pairing)

Purely constructive (`0 Classical.choice`) operations on homogeneous coordinate
representatives (`PointCoordinates F`, `LineCoordinates F`) and the metric-free natural
duality pairing `incidencePairing : PointCoordinates F → LineCoordinates F → F`.
-/

namespace Proofs.Projective

open Realizations
open Realizations.ProjectivePlane
open Proofs.Algebra
open Proofs.Algebra.LawfulField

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
/-- Extensionality for `PointCoordinates`. -/
theorem PointCoordinates.ext {p q : PointCoordinates F}
    (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p; cases q; cases hx; cases hy; cases hz; rfl

omit [ComputableField F] in
/-- Extensionality for `LineCoordinates`. -/
theorem LineCoordinates.ext {l m : LineCoordinates F}
    (ha : l.a = m.a) (hb : l.b = m.b) (hc : l.c = m.c) : l = m := by
  cases l; cases m; cases ha; cases hb; cases hc; rfl

theorem incidentBool_eq_true_iff (p : PointCoordinates F) (l : LineCoordinates F) :
    incidentBool p l = true ↔ incidencePairing p l = 0 :=
  beq_iff_eq

section Laws

variable [LawfulField F]

theorem add_sub_add_eq (a b c d : F) : (a - b) + (c - d) = (a + c) - (b + d) := by
  rw [LawfulField.sub_eq_add_neg, LawfulField.sub_eq_add_neg, LawfulField.sub_eq_add_neg, neg_add]
  ac_rfl

theorem incidencePairing_add (u v : PointCoordinates F) (l : LineCoordinates F) :
    incidencePairing (addPoints u v) l = incidencePairing u l + incidencePairing v l := by
  unfold incidencePairing addPoints
  rw [LawfulField.left_distrib, LawfulField.left_distrib, LawfulField.left_distrib]
  ac_rfl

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

theorem incidencePairing_zero_left (l : LineCoordinates F) :
    incidencePairing ⟨0, 0, 0⟩ l = 0 := by
  unfold incidencePairing; simp

theorem incidencePairing_dual (p : PointCoordinates F) (l : LineCoordinates F) :
    incidencePairing (dualLine l) (dualPoint p) = incidencePairing p l := by
  unfold incidencePairing dualLine dualPoint
  rw [LawfulField.mul_comm p.x l.a, LawfulField.mul_comm p.y l.b, LawfulField.mul_comm p.z l.c]

end Laws

end Proofs.Projective
