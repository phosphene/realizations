import Theory.Configurations
import Proofs.F2ProjectivePlane
import Proofs.F3Fano

/-!
# Proofs.Characteristics (Layer 3 — Two-Sided Syntactic Independence of Fano's Axiom)

Establishes formal two-sided syntactic independence of `Theory.Configurations.FanoAxiom`
from `Theory.Incidence.ProjectivePlane`:
1. **`CHAR-001` (`fano_axiom_false_f2`):** `¬ FanoAxiom (HomogeneousPoint F2) (HomogeneousLine F2)`
   proving `Σ_Proj ⊬ φ_Fano`.
2. **`CHAR-002` (`fano_axiom_true_f3`):** `FanoAxiom (HomogeneousPoint F3) (HomogeneousLine F3)`
   proving `Σ_Proj ⊬ ¬ φ_Fano` (universal over all quadrangles in ℙ²(𝔽₃)).
-/

namespace Proofs.Characteristics

open Realizations
open Theory.Incidence
open Theory.Configurations
open Proofs.Canonical
open Proofs.F2ProjectivePlane
open Proofs.F3ProjectivePlane

private def f2A : HomogeneousPoint F2 := ⟨⟨1, 0, 0⟩, by decide⟩
private def f2B : HomogeneousPoint F2 := ⟨⟨0, 1, 0⟩, by decide⟩
private def f2C : HomogeneousPoint F2 := ⟨⟨0, 0, 1⟩, by decide⟩
private def f2D : HomogeneousPoint F2 := ⟨⟨1, 1, 1⟩, by decide⟩
private def f2P : HomogeneousPoint F2 := ⟨⟨1, 1, 0⟩, by decide⟩
private def f2Q : HomogeneousPoint F2 := ⟨⟨1, 0, 1⟩, by decide⟩
private def f2R : HomogeneousPoint F2 := ⟨⟨0, 1, 1⟩, by decide⟩

private def f2AB   : HomogeneousLine F2 := ⟨⟨0, 0, 1⟩, by decide⟩
private def f2CD   : HomogeneousLine F2 := ⟨⟨1, 1, 0⟩, by decide⟩
private def f2AC   : HomogeneousLine F2 := ⟨⟨0, 1, 0⟩, by decide⟩
private def f2BD   : HomogeneousLine F2 := ⟨⟨1, 0, 1⟩, by decide⟩
private def f2AD   : HomogeneousLine F2 := ⟨⟨0, 1, 1⟩, by decide⟩
private def f2BC   : HomogeneousLine F2 := ⟨⟨1, 0, 0⟩, by decide⟩
private def f2Diag : HomogeneousLine F2 := ⟨⟨1, 1, 1⟩, by decide⟩

private theorem f2_not_collinear {x y z : HomogeneousPoint F2}
    (h : f2ProjLines.any (fun l => f2Spec.inc x l && f2Spec.inc y l && f2Spec.inc z l) = false) :
    ¬ @collinear (HomogeneousPoint F2) (HomogeneousLine F2) _ x y z := by
  rintro ⟨l, hx, hy, hz⟩
  have hAny : f2ProjLines.any (fun l => f2Spec.inc x l && f2Spec.inc y l && f2Spec.inc z l) = true := by
    refine List.any_eq_true.mpr ⟨l, mem_f2ProjLines l, ?_⟩
    simp only [Bool.and_eq_true]
    exact ⟨⟨hx, hy⟩, hz⟩
  rw [h] at hAny
  exact Bool.false_ne_true hAny

private theorem inc2 {p : HomogeneousPoint F2} {l : HomogeneousLine F2} (h : f2Spec.inc p l = true) :
    instProjectivePlaneF2.incident p l := h

/-- **Ledger Promotion Theorem (`CHAR-001`):**
    Fano's Axiom fails in the Fano plane ℙ²(𝔽₂) (characteristic 2). -/
theorem fano_axiom_false_f2 : ¬ FanoAxiom (HomogeneousPoint F2) (HomogeneousLine F2) := by
  intro hFano
  have hQuad : @IsCompleteQuadrangle (HomogeneousPoint F2) (HomogeneousLine F2) _ f2A f2B f2C f2D :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
     f2_not_collinear (by decide), f2_not_collinear (by decide),
     f2_not_collinear (by decide), f2_not_collinear (by decide)⟩
  have hDiag : @IsDiagonalTriple (HomogeneousPoint F2) (HomogeneousLine F2) _ f2A f2B f2C f2D f2P f2Q f2R :=
    ⟨⟨f2AB, f2CD, by decide, inc2 (by decide), inc2 (by decide), inc2 (by decide),
      inc2 (by decide), inc2 (by decide), inc2 (by decide)⟩,
     ⟨f2AC, f2BD, by decide, inc2 (by decide), inc2 (by decide), inc2 (by decide),
      inc2 (by decide), inc2 (by decide), inc2 (by decide)⟩,
     ⟨f2AD, f2BC, by decide, inc2 (by decide), inc2 (by decide), inc2 (by decide),
      inc2 (by decide), inc2 (by decide), inc2 (by decide)⟩⟩
  have hCol : @collinear (HomogeneousPoint F2) (HomogeneousLine F2) _ f2P f2Q f2R :=
    ⟨f2Diag, inc2 (by decide), inc2 (by decide), inc2 (by decide)⟩
  exact hFano f2A f2B f2C f2D f2P f2Q f2R hQuad hDiag hCol

/-- **Ledger Promotion Theorem (`CHAR-002`):**
    Fano's Axiom holds universally across every complete quadrangle in ℙ²(𝔽₃) (characteristic 3). -/
theorem fano_axiom_true_f3 : FanoAxiom (HomogeneousPoint F3) (HomogeneousLine F3) :=
  Proofs.F3Fano.fano_axiom_true_f3

/-- **Complete Two-Sided Syntactic Independence of Fano's Axiom:**
    `ℙ²(𝔽₂) ⊨ Σ_Proj ∧ ¬φ_Fano` and `ℙ²(𝔽₃) ⊨ Σ_Proj ∧ φ_Fano`. -/
theorem fano_independent :
    ¬ FanoAxiom (HomogeneousPoint F2) (HomogeneousLine F2) ∧ FanoAxiom (HomogeneousPoint F3) (HomogeneousLine F3) :=
  ⟨fano_axiom_false_f2, fano_axiom_true_f3⟩

end Proofs.Characteristics
