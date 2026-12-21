module

public import Theory.Polarity
public import Proofs.Algebra.LawfulField
public import Proofs.Canonical
public import Proofs.Projective.UnitPolarity
import Proofs.Algebra.FieldLemmas
import Proofs.Polarity
import Proofs.Projective.Pairing
import Proofs.Projective.Plane
import Proofs.Projective.LineBasis

public section

/-!
# Proofs.Projective.UnitConicOval (Layer 3 — Characteristic Bifurcation of Von Staudt Conics)

Proves two-sided syntactic independence of `Theory.Polarity.Polarity.IsOvalConic`
constructively (`0 Classical.choice`) over arbitrary `[LawfulField F]`:
- `unitPolarity_isOvalConic`: whenever `1 + 1 ≠ 0` (`char ≠ 2`), no three distinct
  absolute points of `unitPolarity F` are collinear.
- `unitPolarity_not_oval_of_char_two`: whenever `1 + 1 = 0` (`char = 2`), the three
  absolute points `[1:1:0]`, `[1:0:1]`, `[0:1:1]` are collinear on `[1:1:1]`.
-/

namespace Proofs.Projective

open Realizations Realizations.ProjectivePlane Realizations.Conic
open Theory.Incidence Theory.Polarity
open Proofs.Algebra Proofs.Algebra.LawfulField Proofs.Canonical Proofs.Polarity

variable {F : Type} [ComputableField F] [LawfulField F]

private theorem exists_point_not_on_line (l : HomogeneousLine F) :
    ∃ w : HomogeneousPoint F, ¬ (homogeneousIncidence F).incident w l := by
  if ha : l.val.a = 0 then
    if hb : l.val.b = 0 then
      have hl := canonicalLine_eq_001_of_ab_zero l ha hb
      refine ⟨⟨⟨0, 0, 1⟩, by simp [isCanonicalPoint]⟩, fun h => ?_⟩
      have hp := (incidentBool_eq_true_iff _ _).mp h
      rw [hl] at hp; unfold incidencePairing at hp; simp at hp
      exact LawfulField.one_ne_zero hp
    else
      refine ⟨⟨⟨0, 1, 0⟩, by simp [isCanonicalPoint]⟩, fun h => ?_⟩
      have hp := (incidentBool_eq_true_iff _ _).mp h
      unfold incidencePairing at hp; simp at hp; exact hb hp
  else
    refine ⟨⟨⟨1, 0, 0⟩, by simp [isCanonicalPoint]⟩, fun h => ?_⟩
    have hp := (incidentBool_eq_true_iff _ _).mp h
    unfold incidencePairing at hp; simp at hp; exact ha hp

private theorem quad_expand (α β u v : F) :
    (α * u - β * v) * (α * u - β * v) =
      α * α * (u * u) - (1 + 1) * α * β * (u * v) + β * β * (v * v) := by
  simp only [LawfulField.sub_eq_add_neg, right_distrib, LawfulField.left_distrib,
    one_mul, mul_neg, neg_mul, neg_add, neg_neg]
  have h1 : α * u * (α * u) = α * α * (u * u) := by ac_rfl
  have h2 : α * u * (β * v) = α * β * (u * v) := by ac_rfl
  have h3 : β * v * (α * u) = α * β * (u * v) := by ac_rfl
  have h4 : β * v * (β * v) = β * β * (v * v) := by ac_rfl
  rw [h1, h2, h3, h4]; ac_rfl

/-- **Universal Constructive Oval Theorem (`char ≠ 2`):**
    Over EVERY `[LawfulField F]` with `1 + 1 ≠ 0`, the von Staudt conic of `unitPolarity F`
    has no three collinear points (`IsOvalConic`). -/
theorem unitPolarity_isOvalConic (hTwo : (1 + 1 : F) ≠ 0) :
    (unitPolarity F).IsOvalConic := by
  intro a b c hab hac hbc ha hb hc ⟨l, hal, hbl, hcl⟩
  rcases exists_point_not_on_line l with ⟨w, hwl⟩
  rcases ray_difference_of_collinear hac.symm hbc.symm hab hcl hal hbl hwl with ⟨α, β, hα, hβ, hEq⟩
  have hQa : unitForm a.val a.val = 0 := (unitForm_zero_iff_incident a a).mpr ha
  have hQb : unitForm b.val b.val = 0 := (unitForm_zero_iff_incident b b).mpr hb
  have hQc : unitForm c.val c.val = 0 := (unitForm_zero_iff_incident c c).mpr hc
  have hExp : unitForm c.val c.val =
      α * α * unitForm a.val a.val - (1 + 1) * α * β * unitForm a.val b.val + β * β * unitForm b.val b.val := by
    rw [hEq]; unfold unitForm subtractPoints scalePoint
    rw [quad_expand α β a.val.x b.val.x, quad_expand α β a.val.y b.val.y, quad_expand α β a.val.z b.val.z]
    simp only [LawfulField.left_distrib, LawfulField.sub_eq_add_neg, neg_add, mul_neg, neg_neg]
    ac_rfl
  rw [hQc, hQa, hQb, mul_zero, mul_zero, LawfulField.add_zero, zero_sub] at hExp
  have hProd : (1 + 1) * α * β * unitForm a.val b.val = 0 := by
    have h := congrArg Neg.neg hExp.symm; simpa only [neg_neg, neg_zero] using h
  have hQab : unitForm a.val b.val = 0 :=
    (mul_eq_zero hProd).resolve_left (mul_ne_zero (mul_ne_zero hTwo hα) hβ)
  have habInc : (homogeneousIncidence F).incident a ((unitPolarity F).polar b) :=
    (unitForm_zero_iff_incident a b).mp hQab
  exact polar_absolute_disjoint homogeneousIncidence_isProjectivePlane (unitPolarity F) hb ha hab habInc

/-- **Characteristic-2 Degeneracy:**
    Over any `[LawfulField F]` with `1 + 1 = 0`, `unitPolarity F` violates `IsOvalConic`
    because `[1:1:0]`, `[1:0:1]`, `[0:1:1]` are three collinear absolute points on `[1:1:1]`. -/
theorem unitPolarity_not_oval_of_char_two (hTwo : (1 + 1 : F) = 0) :
    ¬ (unitPolarity F).IsOvalConic := fun hOval => by
  let p1 : HomogeneousPoint F := ⟨⟨1, 1, 0⟩, by simp [isCanonicalPoint]⟩
  let p2 : HomogeneousPoint F := ⟨⟨1, 0, 1⟩, by simp [isCanonicalPoint]⟩
  let p3 : HomogeneousPoint F := ⟨⟨0, 1, 1⟩, by simp [isCanonicalPoint]⟩
  let l : HomogeneousLine F := ⟨⟨1, 1, 1⟩, by simp [isCanonicalLine]⟩
  have h10 : (1 : F) ≠ 0 := LawfulField.one_ne_zero
  have h12 : p1 ≠ p2 := fun h => h10 (congrArg (·.val.y) h)
  have h13 : p1 ≠ p3 := fun h => h10 (congrArg (·.val.x) h)
  have h23 : p2 ≠ p3 := fun h => h10 (congrArg (·.val.x) h)
  have hAbs : ∀ p : HomogeneousPoint F, unitForm p.val p.val = 0 → (unitPolarity F).isAbsolutePoint p :=
    fun p hp => (unitForm_zero_iff_incident p p).mp hp
  have hInc : ∀ p : HomogeneousPoint F, incidencePairing p.val l.val = 0 →
      (homogeneousIncidence F).incident p l := fun p hp => (incidentBool_eq_true_iff _ _).mpr hp
  exact hOval p1 p2 p3 h12 h13 h23
    (hAbs p1 (by unfold unitForm; dsimp only [p1]; simp [hTwo]))
    (hAbs p2 (by unfold unitForm; dsimp only [p2]; simp))
    (hAbs p3 (by unfold unitForm; dsimp only [p3]; simp))
    ⟨l, hInc p1 (by unfold incidencePairing; dsimp only [p1, l]; simp [hTwo]),
        hInc p2 (by unfold incidencePairing; dsimp only [p2, l]; simp [hTwo]),
        hInc p3 (by unfold incidencePairing; dsimp only [p3, l]; simp [hTwo])⟩

end Proofs.Projective
