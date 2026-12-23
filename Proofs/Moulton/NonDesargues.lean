module

public import Theory.Incidence
public import Theory.Desargues
public import Realizations.Moulton
import Proofs.Algebra.RationalCore
import Proofs.Algebra.Rational
import Proofs.Algebra.RationalOrder
import Proofs.Polarity
import Proofs.Moulton.Warp
import Proofs.Moulton.Plane

public section

/-!
# Proofs.Moulton.NonDesargues (Layer 3 — Sub-Layer P3 Refutation & Contract Transfer)

Transports `IsProjectivePlane` via `moultonCollineation` onto the `Proofs`-free contract
carrier `moultonIncidence`, and proves `¬ DesarguesAxiom moultonIncidence` (`COORD-002`)
via the 7-point affine-translate witness (`T₁ = {(-2,0), (-1,1), (-2,2)}`,
`T₂ = {(0,0), (1,1), (0,2)}`, `o = idealSlope 0`, refracted meet `q = (-4, 4) ∉ H_∞`).
-/

namespace Proofs.Moulton

open Realizations Realizations.Moulton Theory.Incidence Theory.Desargues Theory.Polarity
open Proofs.Algebra.Rational Proofs.Algebra.RationalOrder Proofs.Polarity

/-- Extrinsic reduced Moulton point carrier matching `Verify.Challenge`. -/
abbrev MoultonPointReduced : Type := { p : MoultonPoint // MoultonPoint.isReduced p = true }

/-- Extrinsic reduced Moulton line carrier matching `Verify.Challenge`. -/
abbrev MoultonLineReduced : Type := { l : MoultonLine // MoultonLine.isReduced l = true }

/-- Plain-data incidence structure for the Rational Moulton Plane `ℳ(ℚ)` (`Proofs`-free). -/
abbrev moultonIncidence : IncidenceStructure where
  Point := MoultonPointReduced
  Line := MoultonLineReduced
  incident p l := moultonIncidentBool p.val l.val = true

private theorem evalQ_val (m b x : ReducedRational) :
    (evalQ m b x).val = moultonEval m.val b.val x.val := by
  unfold evalQ moultonEval
  have h1 : Rational.ltBool m.val 0 = true ↔ ratLt m 0 := ltBool_eq_true_iff m 0
  have h2 : Rational.ltBool 0 x.val = true ↔ ratLt 0 x := ltBool_eq_true_iff 0 x
  have hCond : (Rational.ltBool m.val 0 && Rational.ltBool 0 x.val) = true ↔ ratLt m 0 ∧ ratLt 0 x := by
    rw [Bool.and_eq_true, h1, h2]
  cases hb : (Rational.ltBool m.val 0 && Rational.ltBool 0 x.val)
  · have hNot : ¬ (ratLt m 0 ∧ ratLt 0 x) := fun h => by rw [hCond.mpr h] at hb; cases hb
    simp only [hNot, Bool.false_eq_true, ↓reduceIte]; rfl
  · have hYes : ratLt m 0 ∧ ratLt 0 x := hCond.mp hb
    simp only [hYes, ↓reduceIte]; rfl

private theorem val_beq_iff (a b : ReducedRational) : (a.val == b.val) = true ↔ a = b :=
  beq_iff_eq.trans ⟨Subtype.ext, congrArg Subtype.val⟩

private def forgetPoint : MoultonPointQ → MoultonPointReduced
  | .affine x y    => ⟨.affine x.val y.val, by simp [MoultonPoint.isReduced, x.property, y.property]⟩
  | .idealSlope m  => ⟨.idealSlope m.val, m.property⟩
  | .idealVertical => ⟨.idealVertical, rfl⟩

private def liftPoint : MoultonPointReduced → MoultonPointQ
  | ⟨.affine x y, h⟩    => .affine ⟨x, ((Bool.and_eq_true _ _).mp h).1⟩ ⟨y, ((Bool.and_eq_true _ _).mp h).2⟩
  | ⟨.idealSlope m, h⟩  => .idealSlope ⟨m, h⟩
  | ⟨.idealVertical, _⟩ => .idealVertical

private def forgetLine : MoultonLineQ → MoultonLineReduced
  | .sloped m b     => ⟨.sloped m.val b.val, by simp [MoultonLine.isReduced, m.property, b.property]⟩
  | .vertical c     => ⟨.vertical c.val, c.property⟩
  | .lineAtInfinity => ⟨.lineAtInfinity, rfl⟩

private def liftLine : MoultonLineReduced → MoultonLineQ
  | ⟨.sloped m b, h⟩     => .sloped ⟨m, ((Bool.and_eq_true _ _).mp h).1⟩ ⟨b, ((Bool.and_eq_true _ _).mp h).2⟩
  | ⟨.vertical c, h⟩     => .vertical ⟨c, h⟩
  | ⟨.lineAtInfinity, _⟩ => .lineAtInfinity

private def moultonCollineation : Collineation moultonIncidenceQ moultonIncidence where
  toPoint := forgetPoint
  toLine := forgetLine
  invPoint := liftPoint
  invLine := liftLine
  left_inv_point p := by cases p <;> rfl
  right_inv_point p := by cases p with | mk v hv => cases v <;> rfl
  left_inv_line l := by cases l <;> rfl
  right_inv_line l := by cases l with | mk v hv => cases v <;> rfl
  map_incident_iff p l := by
    cases p <;> cases l <;> simp only [forgetPoint, forgetLine, moultonIncQ, moultonIncidentBool]
    · rw [← evalQ_val]; exact val_beq_iff _ _
    · exact val_beq_iff _ _
    · exact ⟨fun h => Bool.false_ne_true h, False.elim⟩
    · exact val_beq_iff _ _
    · exact ⟨fun h => Bool.false_ne_true h, False.elim⟩
    · exact ⟨fun h => Bool.false_ne_true h, False.elim⟩

/-- **Constructive Certified `IsProjectivePlane` on `moultonIncidence`** (`Proofs`-free carrier). -/
theorem moultonIncidence_isProjectivePlane : IsProjectivePlane moultonIncidence :=
  collineation_isProjectivePlane moultonCollineation moultonIncidenceQ_isProjectivePlane

/-- **Ledger Promotion Theorem (`COORD-002`) — Refutation of Desargues in `ℳ(ℚ)`**. -/
theorem moultonIncidence_not_desargues : ¬ DesarguesAxiom moultonIncidence := fun hDes => by
  have hP := moultonIncidence_isProjectivePlane
  let a₁ : MoultonPointReduced := ⟨.affine (Rational.ofInt (-2)) 0, by decide⟩
  let b₁ : MoultonPointReduced := ⟨.affine (Rational.ofInt (-1)) 1, by decide⟩
  let c₁ : MoultonPointReduced := ⟨.affine (Rational.ofInt (-2)) 2, by decide⟩
  let a₂ : MoultonPointReduced := ⟨.affine 0 0, by decide⟩
  let b₂ : MoultonPointReduced := ⟨.affine 1 1, by decide⟩
  let c₂ : MoultonPointReduced := ⟨.affine 0 2, by decide⟩
  let o  : MoultonPointReduced := ⟨.idealSlope 0, by decide⟩
  let la : MoultonLineReduced := ⟨.sloped 0 0, by decide⟩; let lb : MoultonLineReduced := ⟨.sloped 0 1, by decide⟩; let lc : MoultonLineReduced := ⟨.sloped 0 2, by decide⟩
  let ab₁ : MoultonLineReduced := ⟨.sloped 1 2, by decide⟩; let ab₂ : MoultonLineReduced := ⟨.sloped 1 0, by decide⟩
  let bc₁ : MoultonLineReduced := ⟨.sloped (Rational.ofInt (-1)) 0, by decide⟩; let bc₂ : MoultonLineReduced := ⟨.sloped (Rational.mkNormalized (-1) 2) 2, by decide⟩
  let ca₁ : MoultonLineReduced := ⟨.vertical (Rational.ofInt (-2)), by decide⟩; let ca₂ : MoultonLineReduced := ⟨.vertical 0, by decide⟩
  let hInf : MoultonLineReduced := ⟨.lineAtInfinity, rfl⟩
  let p₀ : MoultonPointReduced := ⟨.idealSlope 1, by decide⟩; let q₀ : MoultonPointReduced := ⟨.affine (Rational.ofInt (-4)) 4, by decide⟩; let r₀ : MoultonPointReduced := ⟨.idealVertical, rfl⟩
  have uniqL : ∀ {x y : MoultonPointReduced} {l₁ l₂ : MoultonLineReduced}, x ≠ y →
      moultonIncidence.incident x l₁ → moultonIncidence.incident y l₁ →
      moultonIncidence.incident x l₂ → moultonIncidence.incident y l₂ → l₁ = l₂ :=
    fun {x y l₁ l₂} hxy h1 h2 h3 h4 => by obtain ⟨_, _, hU⟩ := hP.unique_join x y hxy; exact (hU l₁ ⟨h1, h2⟩).trans (hU l₂ ⟨h3, h4⟩).symm
  have uniqP : ∀ {l₁ l₂ : MoultonLineReduced} {x y : MoultonPointReduced}, l₁ ≠ l₂ →
      moultonIncidence.incident x l₁ → moultonIncidence.incident x l₂ →
      moultonIncidence.incident y l₁ → moultonIncidence.incident y l₂ → x = y :=
    fun {l₁ l₂ x y} hne h1 h2 h3 h4 => by obtain ⟨_, _, hU⟩ := hP.unique_meet l₁ l₂ hne; exact (hU x ⟨h1, h2⟩).trans (hU y ⟨h3, h4⟩).symm
  have notColOf : ∀ {x y z : MoultonPointReduced} {l : MoultonLineReduced},
      x ≠ y → moultonIncidence.incident x l → moultonIncidence.incident y l →
      ¬ moultonIncidence.incident z l → ¬ moultonIncidence.collinear x y z :=
    fun hxy hx hy hnz ⟨k, hxk, hyk, hzk⟩ => hnz ((uniqL hxy hxk hyk hx hy) ▸ hzk)
  have hPersp : IsPerspectiveFromPoint moultonIncidence a₁ b₁ c₁ a₂ b₂ c₂ o :=
    ⟨⟨by decide, by decide, by decide, notColOf (l := ab₁) (by decide) (by decide) (by decide) (by decide)⟩,
     ⟨by decide, by decide, by decide, notColOf (l := ab₂) (by decide) (by decide) (by decide) (by decide)⟩,
     by decide, by decide, by decide,
     ⟨la, lb, lc, by decide, by decide, by decide,
       by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  obtain ⟨p, q, r,
    ⟨u1, u2, _, ha1u1, hb1u1, ha2u2, hb2u2, hpu1, hpu2⟩,
    ⟨v1, v2, _, hb1v1, hc1v1, hb2v2, hc2v2, hqv1, hqv2⟩,
    ⟨w1, w2, _, hc1w1, ha1w1, hc2w2, ha2w2, hrw1, hrw2⟩, ⟨k, hpk, hqk, hrk⟩⟩ :=
    hDes a₁ b₁ c₁ a₂ b₂ c₂ o hPersp
  have hu1 : u1 = ab₁ := uniqL (by decide) ha1u1 hb1u1 (by decide) (by decide)
  have hu2 : u2 = ab₂ := uniqL (by decide) ha2u2 hb2u2 (by decide) (by decide)
  have hv1 : v1 = bc₁ := uniqL (by decide) hb1v1 hc1v1 (by decide) (by decide)
  have hv2 : v2 = bc₂ := uniqL (by decide) hb2v2 hc2v2 (by decide) (by decide)
  have hw1 : w1 = ca₁ := uniqL (by decide) hc1w1 ha1w1 (by decide) (by decide)
  have hw2 : w2 = ca₂ := uniqL (by decide) hc2w2 ha2w2 (by decide) (by decide)
  have hpEq : p = p₀ := uniqP (by decide) (hu1 ▸ hpu1) (hu2 ▸ hpu2) (by decide) (by decide)
  have hqEq : q = q₀ := uniqP (by decide) (hv1 ▸ hqv1) (hv2 ▸ hqv2) (by decide) (by decide)
  have hrEq : r = r₀ := uniqP (by decide) (hw1 ▸ hrw1) (hw2 ▸ hrw2) (by decide) (by decide)
  have hkEq : k = hInf := uniqL (by decide) (hpEq ▸ hpk) (hrEq ▸ hrk) (by decide) (by decide)
  exact absurd (hkEq ▸ hqEq ▸ hqk) (by decide)

end Proofs.Moulton
