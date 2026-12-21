module

public import Theory.Configurations
public import Proofs.Algebra.LawfulField
public import Proofs.Canonical
import Proofs.Algebra.FieldLemmas
import Proofs.Projective.Pairing
import Proofs.Projective.Exterior
import Proofs.Projective.Collinear

public section

/-!
# Proofs.Projective.FanoCharTwo (Layer 3 — Characteristic-2 Failure of Fano's Axiom)

Proves constructively (`0 Classical.choice`) that for EVERY `[LawfulField F]` with
`1 + 1 = 0`, the standard quadrangle `[1:0:0], [0:1:0], [0:0:1], [1:1:1]` has collinear
diagonal points `[1:1:0], [1:0:1], [0:1:1]` on `[1:1:1]`, refuting `FanoAxiom`.
-/

namespace Proofs.Projective

open Realizations Realizations.ProjectivePlane Theory.Incidence Theory.Configurations
open Proofs.Algebra Proofs.Algebra.LawfulField Proofs.Canonical

variable {F : Type} [ComputableField F] [LawfulField F]

/-- **Characteristic-2 Fano Failure** over ANY `[LawfulField F]` with `1 + 1 = 0`. -/
theorem not_fano_of_characteristic_two (hTwo : (1 + 1 : F) = 0) :
    ¬ FanoAxiom (homogeneousIncidence F) := by
  intro hFano
  let pA : HomogeneousPoint F := ⟨⟨1, 0, 0⟩, by simp [isCanonicalPoint]⟩
  let pB : HomogeneousPoint F := ⟨⟨0, 1, 0⟩, by simp [isCanonicalPoint]⟩
  let pC : HomogeneousPoint F := ⟨⟨0, 0, 1⟩, by simp [isCanonicalPoint]⟩
  let pD : HomogeneousPoint F := ⟨⟨1, 1, 1⟩, by simp [isCanonicalPoint]⟩
  let pP : HomogeneousPoint F := ⟨⟨1, 1, 0⟩, by simp [isCanonicalPoint]⟩
  let pQ : HomogeneousPoint F := ⟨⟨1, 0, 1⟩, by simp [isCanonicalPoint]⟩
  let pR : HomogeneousPoint F := ⟨⟨0, 1, 1⟩, by simp [isCanonicalPoint]⟩
  let lAB : HomogeneousLine F := ⟨⟨0, 0, 1⟩, by simp [isCanonicalLine]⟩
  let lCD : HomogeneousLine F := ⟨⟨1, 1, 0⟩, by simp [isCanonicalLine]⟩
  let lAC : HomogeneousLine F := ⟨⟨0, 1, 0⟩, by simp [isCanonicalLine]⟩
  let lBD : HomogeneousLine F := ⟨⟨1, 0, 1⟩, by simp [isCanonicalLine]⟩
  let lAD : HomogeneousLine F := ⟨⟨0, 1, 1⟩, by simp [isCanonicalLine]⟩
  let lBC : HomogeneousLine F := ⟨⟨1, 0, 0⟩, by simp [isCanonicalLine]⟩
  let lDiag : HomogeneousLine F := ⟨⟨1, 1, 1⟩, by simp [isCanonicalLine]⟩
  have h10 : (1 : F) ≠ 0 := LawfulField.one_ne_zero
  have hInc : ∀ (p : PointCoordinates F) (l : LineCoordinates F),
      incidencePairing p l = 0 → incidentBool p l = true := fun p l h =>
    (incidentBool_eq_true_iff p l).mpr h
  have hnc : ∀ (u v w : HomogeneousPoint F), exteriorBracket u.val v.val w.val ≠ 0 →
      ¬ (homogeneousIncidence F).collinear u v w :=
    fun _ _ _ hDet ⟨_, hu, hv, hw⟩ => hDet (exteriorBracket_eq_zero_of_incident hu hv hw)
  have hne : ∀ (u v : HomogeneousPoint F), u.val.x ≠ v.val.x ∨ u.val.y ≠ v.val.y ∨ u.val.z ≠ v.val.z → u ≠ v :=
    fun _ _ h heq => by
      rcases h with hx | hy | hz
      · exact hx (congrArg (·.val.x) heq)
      · exact hy (congrArg (·.val.y) heq)
      · exact hz (congrArg (·.val.z) heq)
  have hneL : ∀ (l m : HomogeneousLine F), l.val.a ≠ m.val.a ∨ l.val.b ≠ m.val.b → l ≠ m :=
    fun _ _ h heq => by
      rcases h with ha | hb
      · exact ha (congrArg (·.val.a) heq)
      · exact hb (congrArg (·.val.b) heq)
  refine hFano pA pB pC pD pP pQ pR
    ⟨hne pA pB (Or.inl h10), hne pA pC (Or.inl h10), hne pA pD (Or.inr (Or.inl h10.symm)),
     hne pB pC (Or.inr (Or.inl h10)), hne pB pD (Or.inl h10.symm), hne pC pD (Or.inl h10.symm),
     hnc pA pB pC (by dsimp only [pA, pB, pC, exteriorBracket, incidencePairing, join]; simp [h10]),
     hnc pA pB pD (by dsimp only [pA, pB, pD, exteriorBracket, incidencePairing, join]; simp [h10]),
     hnc pA pC pD (by dsimp only [pA, pC, pD, exteriorBracket, incidencePairing, join]; simp [neg_ne_zero h10]),
     hnc pB pC pD (by dsimp only [pB, pC, pD, exteriorBracket, incidencePairing, join]; simp [h10])⟩
    ⟨⟨lAB, lCD, hneL lAB lCD (Or.inl h10.symm),
      hInc _ _ (by dsimp only [pA, lAB, incidencePairing]; simp),
      hInc _ _ (by dsimp only [pB, lAB, incidencePairing]; simp),
      hInc _ _ (by dsimp only [pC, lCD, incidencePairing]; simp),
      hInc _ _ (by dsimp only [pD, lCD, incidencePairing]; simp [hTwo]),
      hInc _ _ (by dsimp only [pP, lAB, incidencePairing]; simp),
      hInc _ _ (by dsimp only [pP, lCD, incidencePairing]; simp [hTwo])⟩,
     ⟨lAC, lBD, hneL lAC lBD (Or.inl h10.symm),
      hInc _ _ (by dsimp only [pA, lAC, incidencePairing]; simp),
      hInc _ _ (by dsimp only [pC, lAC, incidencePairing]; simp),
      hInc _ _ (by dsimp only [pB, lBD, incidencePairing]; simp),
      hInc _ _ (by dsimp only [pD, lBD, incidencePairing]; simp [hTwo]),
      hInc _ _ (by dsimp only [pQ, lAC, incidencePairing]; simp),
      hInc _ _ (by dsimp only [pQ, lBD, incidencePairing]; simp [hTwo])⟩,
     ⟨lAD, lBC, hneL lAD lBC (Or.inl h10.symm),
      hInc _ _ (by dsimp only [pA, lAD, incidencePairing]; simp),
      hInc _ _ (by dsimp only [pD, lAD, incidencePairing]; simp [hTwo]),
      hInc _ _ (by dsimp only [pB, lBC, incidencePairing]; simp),
      hInc _ _ (by dsimp only [pC, lBC, incidencePairing]; simp),
      hInc _ _ (by dsimp only [pR, lAD, incidencePairing]; simp [hTwo]),
      hInc _ _ (by dsimp only [pR, lBC, incidencePairing]; simp)⟩⟩
    ⟨lDiag, hInc _ _ (by dsimp only [pP, lDiag, incidencePairing]; simp [hTwo]),
            hInc _ _ (by dsimp only [pQ, lDiag, incidencePairing]; simp [hTwo]),
            hInc _ _ (by dsimp only [pR, lDiag, incidencePairing]; simp [hTwo])⟩

end Proofs.Projective
