module

public import Theory.Polarity
public import Realizations.Conic
public import Proofs.Algebra.LawfulField
public import Proofs.Canonical
import Proofs.Algebra.FieldLemmas
import Proofs.Projective.Pairing

public section

/-!
# Proofs.Projective.UnitPolarity (Layer 3 — Parametric Von Staudt Unit Conic Polarity)

Constructively (`0 Classical.choice`) realizes the diagonal polarity `[x:y:z] ↦ [x:y:-z]`
on `homogeneousIncidence F` for EVERY `[LawfulField F]`, proving that its synthetic
von Staudt absolute locus coincides identically with `Realizations.Conic.unitConicBool`
(`x² + y² - z² = 0`, bridging `IDEAL-001` to `Theory.Polarity`).
-/

namespace Proofs.Projective

open Realizations Realizations.ProjectivePlane Realizations.Conic
open Theory.Incidence Theory.Polarity
open Proofs.Algebra Proofs.Algebra.LawfulField Proofs.Canonical

variable {F : Type} [ComputableField F]

/-- Symmetric bilinear form `u.x·v.x + u.y·v.y - u.z·v.z` defining the unit conic polarity. -/
@[expose] def unitForm (u v : PointCoordinates F) : F :=
  u.x * v.x + u.y * v.y - u.z * v.z

private theorem isCanonicalLine_unitPolarLine (p : HomogeneousPoint F) :
    isCanonicalLine (unitPolarLine p.val) = true := by
  have hp := p.property
  unfold isCanonicalPoint at hp
  unfold unitPolarLine isCanonicalLine
  cases hxy : (p.val.x == 0 && p.val.y == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp ⊢
    rcases hp with (h1 | ⟨h1, h2⟩) | ⟨⟨h1, h2⟩, _⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exfalso; simp [h1, h2] at hxy
  · simp

private theorem isCanonicalPoint_unitPolePoint (l : HomogeneousLine F) :
    isCanonicalPoint (unitPolePoint l.val) = true := by
  have hl := l.property
  unfold isCanonicalLine at hl
  unfold unitPolePoint isCanonicalPoint
  cases hab : (l.val.a == 0 && l.val.b == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hl ⊢
    rcases hl with (h1 | ⟨h1, h2⟩) | ⟨⟨h1, h2⟩, _⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exfalso; simp [h1, h2] at hab
  · simp

section Lawful

variable [LawfulField F]

theorem canonical_eq_001_of_xy_zero (p : HomogeneousPoint F)
    (hx : p.val.x = 0) (hy : p.val.y = 0) : p.val = ⟨0, 0, 1⟩ := by
  have hp := p.property
  unfold isCanonicalPoint at hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with (h1 | ⟨_, h2⟩) | ⟨⟨_, _⟩, h3⟩
  · exact absurd (hx.symm.trans h1) LawfulField.one_ne_zero.symm
  · exact absurd (hy.symm.trans h2) LawfulField.one_ne_zero.symm
  · exact PointCoordinates.ext hx hy h3

theorem canonicalLine_eq_001_of_ab_zero (l : HomogeneousLine F)
    (ha : l.val.a = 0) (hb : l.val.b = 0) : l.val = ⟨0, 0, 1⟩ := by
  have hl := l.property
  unfold isCanonicalLine at hl
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hl
  rcases hl with (h1 | ⟨_, h2⟩) | ⟨⟨_, _⟩, h3⟩
  · exact absurd (ha.symm.trans h1) LawfulField.one_ne_zero.symm
  · exact absurd (hb.symm.trans h2) LawfulField.one_ne_zero.symm
  · exact LineCoordinates.ext ha hb h3

private theorem unitForm_zero_iff_polar_inc (p q : HomogeneousPoint F) :
    unitForm p.val q.val = 0 ↔
      (homogeneousIncidence F).incident p ⟨unitPolarLine q.val, isCanonicalLine_unitPolarLine q⟩ := by
  change unitForm p.val q.val = 0 ↔ incidentBool p.val (unitPolarLine q.val) = true
  rw [incidentBool_eq_true_iff]
  unfold unitForm unitPolarLine incidencePairing
  cases hxy : (q.val.x == 0 && q.val.y == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte, LawfulField.sub_eq_add_neg, neg_mul,
      LawfulField.mul_comm q.val.x p.val.x, LawfulField.mul_comm q.val.y p.val.y,
      LawfulField.mul_comm q.val.z p.val.z]
  · simp only [↓reduceIte]
    have hxy' : q.val.x = 0 ∧ q.val.y = 0 := by
      simpa only [Bool.and_eq_true, beq_iff_eq] using hxy
    rw [canonical_eq_001_of_xy_zero q hxy'.1 hxy'.2]
    simp only [zero_mul, mul_zero, LawfulField.add_zero, zero_add, zero_sub, LawfulField.mul_one, one_mul]
    exact ⟨fun h => by rw [← neg_neg p.val.z, h, neg_zero], fun h => by rw [h, neg_zero]⟩

/-- **Parametric Unit Conic Polarity** `[x:y:z] ↦ [x:y:-z]` over EVERY `[LawfulField F]`. -/
def unitPolarity (F : Type) [ComputableField F] [LawfulField F] :
    Polarity (homogeneousIncidence F) where
  polar p := ⟨unitPolarLine p.val, isCanonicalLine_unitPolarLine p⟩
  pole l := ⟨unitPolePoint l.val, isCanonicalPoint_unitPolePoint l⟩
  pole_polar p := by
    apply Subtype.ext; dsimp only [unitPolarLine, unitPolePoint]
    cases hxy : (p.val.x == 0 && p.val.y == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, hxy]
      exact PointCoordinates.ext rfl rfl (neg_neg p.val.z)
    · have hxy' : p.val.x = 0 ∧ p.val.y = 0 := by simpa only [Bool.and_eq_true, beq_iff_eq] using hxy
      simp [canonical_eq_001_of_xy_zero p hxy'.1 hxy'.2]
  polar_pole l := by
    apply Subtype.ext; dsimp only [unitPolarLine, unitPolePoint]
    cases hab : (l.val.a == 0 && l.val.b == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, hab]
      exact LineCoordinates.ext rfl rfl (neg_neg l.val.c)
    · have hab' : l.val.a = 0 ∧ l.val.b = 0 := by simpa only [Bool.and_eq_true, beq_iff_eq] using hab
      simp [canonicalLine_eq_001_of_ab_zero l hab'.1 hab'.2]
  reciprocity p q := by
    rw [← unitForm_zero_iff_polar_inc p q, ← unitForm_zero_iff_polar_inc q p]
    unfold unitForm
    rw [LawfulField.mul_comm p.val.x q.val.x, LawfulField.mul_comm p.val.y q.val.y,
        LawfulField.mul_comm p.val.z q.val.z]

theorem unitForm_zero_iff_incident (p q : HomogeneousPoint F) :
    unitForm p.val q.val = 0 ↔ (homogeneousIncidence F).incident p ((unitPolarity F).polar q) :=
  unitForm_zero_iff_polar_inc p q

/-- **Bridge from Synthetic Von Staudt Conic to `Realizations.Conic.unitConicBool`:**
    a point `p` is absolute under `unitPolarity F` iff `x² + y² - z² = 0`. -/
theorem unitPolarity_absolute_iff_unitConic (p : HomogeneousPoint F) :
    (unitPolarity F).isAbsolutePoint p ↔ unitConicBool p.val = true := by
  change (homogeneousIncidence F).incident p ((unitPolarity F).polar p) ↔ unitConicBool p.val = true
  rw [← unitForm_zero_iff_incident p p]
  unfold unitForm unitConicBool
  exact beq_iff_eq.symm

end Lawful

end Proofs.Projective
