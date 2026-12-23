module

public import Proofs.Projective.Pairing
public import Proofs.Canonical
import Proofs.Algebra.FieldLemmas

public section

/-!
# Proofs.Projective.CanonicalProps (Layer 3 — Canonical Homogeneous Representatives & Parity)

Sub-Layer P2 purely constructive (`0 Classical.choice`) properties of canonical homogeneous
representatives (`HomogeneousPoint F`, `HomogeneousLine F`) over any `[LawfulField F]`:
- Declarative `Incident p l` bridged to `incidentBool`
- Computable `canonicalPoint` / `canonicalLine` with `canonicalPoint_spec` & `eq_of_scale`
- Universal Layer 1c ↔ Sub-Layer P2 parity (`normalize` / `normalizeLine`)
-/

namespace Proofs.Projective

open Realizations Realizations.ProjectivePlane Proofs.Algebra Proofs.Algebra.LawfulField Proofs.Canonical

variable {F : Type} [ComputableField F]

/-- Declarative projective incidence `⟨p, l⟩ = 0` on canonical homogeneous elements. -/
@[expose] def Incident (p : HomogeneousPoint F) (l : HomogeneousLine F) : Prop :=
  incidencePairing p.val l.val = 0

theorem Incident.eq_zero {p : HomogeneousPoint F} {l : HomogeneousLine F}
    (h : Incident p l) : incidencePairing p.val l.val = 0 := h

@[simp] theorem incidentBool_eq_true_iff_incident
    (p : HomogeneousPoint F) (l : HomogeneousLine F) :
    incidentBool p.val l.val = true ↔ Incident p l :=
  incidentBool_eq_true_iff p.val l.val

/-- Computable canonical point representative of any non-zero triple (`0 Classical.choice`). -/
@[expose] def canonicalPoint (v : PointCoordinates F) (hv : v ≠ ⟨0, 0, 0⟩) :
    HomogeneousPoint F :=
  if hx : v.x = 0 then
    if hy : v.y = 0 then
      if hz : v.z = 0 then False.elim (hv (PointCoordinates.ext hx hy hz))
      else ⟨⟨0, 0, 1⟩, by simp [isCanonicalPoint]⟩
    else ⟨⟨0, 1, ComputableField.inv v.y * v.z⟩, by simp [isCanonicalPoint]⟩
  else ⟨⟨1, ComputableField.inv v.x * v.y, ComputableField.inv v.x * v.z⟩, by simp [isCanonicalPoint]⟩

/-- Leading non-zero coordinate witness pairing any non-zero triple with `canonicalPoint`. -/
@[expose] def canonicalPointScale (v : PointCoordinates F) : F :=
  if v.x = 0 then (if v.y = 0 then v.z else v.y) else v.x

/-- Computable canonical line representative of any non-zero line triple (`0 Classical.choice`). -/
@[expose] def canonicalLine (l : LineCoordinates F) (hl : l ≠ ⟨0, 0, 0⟩) :
    HomogeneousLine F :=
  dualHomogeneousPoint (canonicalPoint (dualLine l) (dualLine_ne_zero hl))

section Laws

variable [LawfulField F]

theorem incident_dual_iff (p : HomogeneousPoint F) (l : HomogeneousLine F) :
    Incident (dualHomogeneousLine l) (dualHomogeneousPoint p) ↔ Incident p l := by
  unfold Incident; exact (incidencePairing_dual p.val l.val).symm ▸ Iff.rfl

/-- Every canonical `HomogeneousPoint` is non-zero. -/
theorem canonical_ne_zero (p : HomogeneousPoint F) : p.val ≠ ⟨0, 0, 0⟩ := fun h => by
  have hp := p.property; rw [h] at hp; unfold isCanonicalPoint at hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with (h0 | ⟨_, h0⟩) | ⟨⟨_, _⟩, h0⟩ <;> exact LawfulField.one_ne_zero h0.symm

/-- Specification of computable `canonicalPoint`: scales back to `v` by a non-zero scalar. -/
theorem canonicalPoint_spec (v : PointCoordinates F) (hv : v ≠ ⟨0, 0, 0⟩) :
    canonicalPointScale v ≠ 0 ∧ v = scalePoint (canonicalPoint v hv).val (canonicalPointScale v) := by
  have cancel : ∀ a b : F, a ≠ 0 → b = a * (ComputableField.inv a * b) := fun a b ha => by
    rw [← LawfulField.mul_assoc, LawfulField.mul_inv_cancel a ha, one_mul]
  unfold canonicalPoint canonicalPointScale
  if hx : v.x = 0 then
    if hy : v.y = 0 then
      if hz : v.z = 0 then exact absurd (PointCoordinates.ext hx hy hz) hv
      else
        refine ⟨by simp [hx, hy, hz], ?_⟩; simp only [hx, hy, hz, ↓reduceDIte, ↓reduceIte]
        exact PointCoordinates.ext (by simp [scalePoint, hx]) (by simp [scalePoint, hy]) (by simp [scalePoint])
    else
      refine ⟨by simp [hx, hy], ?_⟩; simp only [hx, hy, ↓reduceDIte, ↓reduceIte]
      exact PointCoordinates.ext (by simp [scalePoint, hx]) (by simp [scalePoint]) (cancel _ _ hy)
  else
    refine ⟨by simp [hx], ?_⟩; simp only [hx, ↓reduceDIte, ↓reduceIte]
    exact PointCoordinates.ext (by simp [scalePoint]) (cancel _ _ hx) (cancel _ _ hx)

/-- Every non-zero point coordinate triple scales uniquely from a canonical `HomogeneousPoint`. -/
theorem exists_canonical_of_ne_zero {v : PointCoordinates F} (hv : v ≠ ⟨0, 0, 0⟩) :
    ∃ (p : HomogeneousPoint F) (s : F), s ≠ 0 ∧ v = scalePoint p.val s :=
  ⟨canonicalPoint v hv, canonicalPointScale v, canonicalPoint_spec v hv⟩

/-- **Universal Layer 1c ↔ Sub-Layer P2 Point Parity** over EVERY `[LawfulField F]`. -/
theorem normalize_eq_some_canonicalPoint {v : PointCoordinates F} (hv : v ≠ ⟨0, 0, 0⟩) :
    normalize v = some (canonicalPoint v hv).val := by
  unfold normalize canonicalPoint
  if hx : v.x = 0 then
    if hy : v.y = 0 then
      if hz : v.z = 0 then exact absurd (PointCoordinates.ext hx hy hz) hv
      else simp [hx, hy, hz, bne_iff_ne.mpr hz]
    else simp [hx, hy, bne_iff_ne.mpr hy, LawfulField.mul_comm]
  else simp [hx, bne_iff_ne.mpr hx, LawfulField.mul_comm]

/-- **Universal Layer 1c ↔ Sub-Layer P2 Line Parity** over EVERY `[LawfulField F]`. -/
theorem normalizeLine_eq_some_canonicalLine {l : LineCoordinates F} (hl : l ≠ ⟨0, 0, 0⟩) :
    normalizeLine l = some (canonicalLine l hl).val :=
  congrArg (Option.map dualPoint) (normalize_eq_some_canonicalPoint (dualLine_ne_zero hl))

@[simp] theorem incident_canonicalLine_iff {p : HomogeneousPoint F}
    {l : LineCoordinates F} (hl : l ≠ ⟨0, 0, 0⟩) :
    Incident p (canonicalLine l hl) ↔ incidencePairing p.val l = 0 := by
  obtain ⟨hs, hEq⟩ := canonicalPoint_spec (dualLine l) (dualLine_ne_zero hl)
  have hPair : incidencePairing p.val l =
      canonicalPointScale (dualLine l) * incidencePairing p.val (canonicalLine l hl).val :=
    (congrArg (incidencePairing p.val) (eq_dualPoint_of_dualLine_eq hEq)).trans
      (incidencePairing_scale_dual p.val _ _)
  unfold Incident; rw [hPair]
  exact ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero h).resolve_left hs⟩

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
  subst hS1; exact Subtype.ext (by simpa [scalePoint_one] using h.symm)

theorem HomogeneousPoint.eq_of_scale {p q : HomogeneousPoint F} {c : F}
    (h : p.val = scalePoint q.val c) : p = q := by
  have hc : c ≠ 0 := by rintro rfl; rw [scalePoint_zero] at h; exact canonical_ne_zero p h
  exact (canonical_eq_of_scale hc h).symm

end Laws

end Proofs.Projective
