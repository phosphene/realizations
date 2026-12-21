module

public import Theory.Configurations
public import Proofs.Algebra.LawfulField
public import Proofs.Canonical
import Proofs.Algebra.FieldLemmas
import Proofs.Projective.Pairing
import Proofs.Projective.Exterior
import Proofs.Projective.Syzygy
import Proofs.Projective.Collinear
import Proofs.Projective.MeetScaling
import Proofs.Projective.FanoDiagonals
import Proofs.Projective.FanoCharTwo

public section

/-!
# Proofs.Projective.FanoChar (Layer 3 — Complete Two-Sided Fano Characterization)

Proves constructively (`0 Classical.choice`) for EVERY `[LawfulField F]`:
- `fano_of_characteristic_ne_two`: `(1 + 1 : F) ≠ 0 → FanoAxiom (homogeneousIncidence F)`
- `fano_iff_characteristic_ne_two`: `FanoAxiom (homogeneousIncidence F) ↔ (1 + 1 : F) ≠ 0`
-/

namespace Proofs.Projective

open Realizations Realizations.ProjectivePlane Theory.Incidence Theory.Configurations
open Proofs.Algebra Proofs.Algebra.LawfulField Proofs.Canonical

variable {F : Type} [ComputableField F] [LawfulField F]

/-- **Universal Fano's Axiom for every `LawfulField F` with `char ≠ 2` (constructive).** -/
theorem fano_of_characteristic_ne_two (hTwo : (1 + 1 : F) ≠ 0) :
    FanoAxiom (homogeneousIncidence F) := by
  intro a b c d p q r hQuad hDiag hCol
  rcases hQuad with ⟨hab, hac, had, hbc, hbd, hcd, hABC, hABD, hACD, hBCD⟩
  rcases hDiag with ⟨⟨ab, cd, habcd, ha1, hb1, hc1, hd1, hp1, hp2⟩,
                     ⟨ac, bd, hacbd, ha2, hc2, hb2, hd2, hq1, hq2⟩,
                     ⟨ad, bc, hadbc, ha3, hd3, hb3, hc3, hr1, hr2⟩⟩
  let Δ := exteriorBracket a.val b.val c.val
  let α := exteriorBracket d.val b.val c.val
  let β := exteriorBracket a.val d.val c.val
  let γ := exteriorBracket a.val b.val d.val
  have hΔ : Δ ≠ 0 := exteriorBracket_ne_zero_of_not_collinear hab hABC
  have hα : α ≠ 0 := fun hz => exteriorBracket_ne_zero_of_not_collinear hbc hBCD
    (by rw [exteriorBracket_cyclic, exteriorBracket_cyclic]; exact hz)
  have hβ : β ≠ 0 := fun hz => exteriorBracket_ne_zero_of_not_collinear hac hACD
    (by rw [exteriorBracket_cyclic, exteriorBracket_swap12, ← exteriorBracket_cyclic]
        exact (congrArg Neg.neg hz).trans neg_zero)
  have hγ : γ ≠ 0 := exteriorBracket_ne_zero_of_not_collinear hab hABD
  have hSyz := grassmann_plucker_syzygy a.val b.val c.val d.val
  let p' := addPoints (scalePoint a.val α) (scalePoint b.val β)
  let q' := addPoints (scalePoint a.val α) (scalePoint c.val γ)
  let r' := addPoints (scalePoint b.val β) (scalePoint c.val γ)
  have hDet : exteriorBracket p' q' r' ≠ 0 := by
    rw [diagonal_exteriorBracket]
    exact neg_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hTwo hα) hβ) hγ) hΔ)
  have hPne : p' ≠ ⟨0, 0, 0⟩ := fun h => hDet (by rw [h]; unfold exteriorBracket incidencePairing join; simp)
  have hQne : q' ≠ ⟨0, 0, 0⟩ := fun h => hDet (by rw [h]; unfold exteriorBracket incidencePairing join; simp)
  have hRne : r' ≠ ⟨0, 0, 0⟩ := fun h => hDet (by rw [h]; unfold exteriorBracket incidencePairing; simp)
  have hPcd : incidencePairing p' cd.val = 0 := by
    have h := congrArg (incidencePairing · cd.val) hSyz
    rw [incidencePairing_scale, incidencePairing_add, incidencePairing_add,
        incidencePairing_scale, incidencePairing_scale, incidencePairing_scale,
        (incidentBool_eq_true_iff _ _).mp hd1, (incidentBool_eq_true_iff _ _).mp hc1,
        mul_zero, mul_zero, LawfulField.add_zero] at h
    rw [incidencePairing_add, incidencePairing_scale, incidencePairing_scale]
    exact h.symm
  have hQbd : incidencePairing q' bd.val = 0 := by
    have h := congrArg (incidencePairing · bd.val) hSyz
    rw [incidencePairing_scale, incidencePairing_add, incidencePairing_add,
        incidencePairing_scale, incidencePairing_scale, incidencePairing_scale,
        (incidentBool_eq_true_iff _ _).mp hd2, (incidentBool_eq_true_iff _ _).mp hb2,
        mul_zero, mul_zero, zero_add] at h
    rw [incidencePairing_add, incidencePairing_scale, incidencePairing_scale]
    exact h.symm
  have hRad : incidencePairing r' ad.val = 0 := by
    have h := congrArg (incidencePairing · ad.val) hSyz
    rw [incidencePairing_scale, incidencePairing_add, incidencePairing_add,
        incidencePairing_scale, incidencePairing_scale, incidencePairing_scale,
        (incidentBool_eq_true_iff _ _).mp hd3, (incidentBool_eq_true_iff _ _).mp ha3,
        mul_zero, mul_zero, zero_add] at h
    rw [incidencePairing_add, incidencePairing_scale, incidencePairing_scale]
    exact h.symm
  rcases scale_diag_of_meet hPne habcd (pairing_comb_zero ha1 hb1) hPcd hp1 hp2 with ⟨sp, _, hPp⟩
  rcases scale_diag_of_meet hQne hacbd (pairing_comb_zero ha2 hc2) hQbd hq1 hq2 with ⟨sq, _, hQq⟩
  rcases scale_diag_of_meet hRne hadbc hRad (pairing_comb_zero hb3 hc3) hr1 hr2 with ⟨sr, _, hRr⟩
  rcases hCol with ⟨l, hpl, hql, hrl⟩
  have h0 : exteriorBracket p.val q.val r.val = 0 := exteriorBracket_eq_zero_of_incident hpl hql hrl
  rw [hPp, hQq, hRr, exteriorBracket_scale_1, exteriorBracket_scale_2, exteriorBracket_scale_3,
      h0, mul_zero, mul_zero, mul_zero] at hDet
  exact hDet rfl

/-- **Complete Two-Sided Characterization of Fano's Axiom over Every `LawfulField F`:**
    `ℙ²(F)` satisfies Fano's axiom if and only if `char(F) ≠ 2` (`1 + 1 ≠ 0`). -/
theorem fano_iff_characteristic_ne_two :
    FanoAxiom (homogeneousIncidence F) ↔ (1 + 1 : F) ≠ 0 :=
  ⟨fun hFano hTwo => not_fano_of_characteristic_two hTwo hFano, fano_of_characteristic_ne_two⟩

end Proofs.Projective
