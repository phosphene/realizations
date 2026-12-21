module

public import Theory.Incidence
import Theory.Duality

public section

/-!
# Proofs.Duality (Layer 3 — Purely Synthetic Projective Duality)

Proves general syntactic projective duality (`IsProjectivePlane I → IsProjectivePlane I.dual`)
purely from the three incidence axioms in Lean 4 `Init`—zero coordinates, zero `Realizations`,
zero `Classical.choice`. Constructs a non-concurrent complete quadrilateral from the four
cyclic sides `AB, BC, CD, DA` of any primal non-degenerate quadrangle.
-/

namespace Proofs.Duality

open Theory.Incidence
open Theory.Duality

/-- Purely synthetic existence of a non-degenerate complete quadrilateral in any projective plane. -/
theorem dual_quadrilateral_exists {I : IncidenceStructure} (hI : IsProjectivePlane I) :
    ∃ l₁ l₂ l₃ l₄ : I.Line,
      l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₁ ≠ l₄ ∧
      l₂ ≠ l₃ ∧ l₂ ≠ l₄ ∧ l₃ ≠ l₄ ∧
      ¬ I.concurrent l₁ l₂ l₃ ∧ ¬ I.concurrent l₁ l₂ l₄ ∧
      ¬ I.concurrent l₁ l₃ l₄ ∧ ¬ I.concurrent l₂ l₃ l₄ := by
  rcases hI.non_degenerate_quadrangle with
    ⟨A, B, C, D, hAB, hAC, hAD, hBC, hBD, hCD, hABC, hABD, hACD, hBCD⟩
  rcases hI.unique_join A B hAB with ⟨l₁, ⟨hA1, hB1⟩, _⟩
  rcases hI.unique_join B C hBC with ⟨l₂, ⟨hB2, hC2⟩, _⟩
  rcases hI.unique_join C D hCD with ⟨l₃, ⟨hC3, hD3⟩, _⟩
  rcases hI.unique_join D A (Ne.symm hAD) with ⟨l₄, ⟨hD4, hA4⟩, _⟩
  have h12 : l₁ ≠ l₂ := fun h => hABC ⟨l₁, hA1, hB1, h ▸ hC2⟩
  have h13 : l₁ ≠ l₃ := fun h => hABC ⟨l₁, hA1, hB1, h ▸ hC3⟩
  have h14 : l₁ ≠ l₄ := fun h => hABD ⟨l₁, hA1, hB1, h ▸ hD4⟩
  have h23 : l₂ ≠ l₃ := fun h => hBCD ⟨l₂, hB2, hC2, h ▸ hD3⟩
  have h24 : l₂ ≠ l₄ := fun h => hBCD ⟨l₂, hB2, hC2, h ▸ hD4⟩
  have h34 : l₃ ≠ l₄ := fun h => hACD ⟨l₃, h ▸ hA4, hC3, hD3⟩
  refine ⟨l₁, l₂, l₃, l₄, h12, h13, h14, h23, h24, h34, ?_, ?_, ?_, ?_⟩
  · rintro ⟨X, hX1, hX2, hX3⟩
    rcases hI.unique_meet l₁ l₂ h12 with ⟨_, _, hUniq⟩
    have hXB : X = B := (hUniq X ⟨hX1, hX2⟩).trans (hUniq B ⟨hB1, hB2⟩).symm
    exact hBCD ⟨l₃, hXB ▸ hX3, hC3, hD3⟩
  · rintro ⟨X, hX1, hX2, hX4⟩
    rcases hI.unique_meet l₁ l₂ h12 with ⟨_, _, hUniq⟩
    have hXB : X = B := (hUniq X ⟨hX1, hX2⟩).trans (hUniq B ⟨hB1, hB2⟩).symm
    exact hABD ⟨l₄, hA4, hXB ▸ hX4, hD4⟩
  · rintro ⟨X, hX1, hX3, hX4⟩
    rcases hI.unique_meet l₁ l₄ h14 with ⟨_, _, hUniq⟩
    have hXA : X = A := (hUniq X ⟨hX1, hX4⟩).trans (hUniq A ⟨hA1, hA4⟩).symm
    exact hACD ⟨l₃, hXA ▸ hX3, hC3, hD3⟩
  · rintro ⟨X, hX2, hX3, hX4⟩
    rcases hI.unique_meet l₃ l₄ h34 with ⟨_, _, hUniq⟩
    have hXD : X = D := (hUniq X ⟨hX3, hX4⟩).trans (hUniq D ⟨hD3, hD4⟩).symm
    exact hBCD ⟨l₂, hB2, hC2, hXD ▸ hX2⟩

/-- **Purely Synthetic Projective Duality:**
    If `I` is a projective plane, then `I.dual` is also a projective plane. -/
theorem dual_isProjectivePlane {I : IncidenceStructure} (hI : IsProjectivePlane I) :
    IsProjectivePlane I.dual :=
  isProjectivePlane_dual_of_quadrilateral hI (dual_quadrilateral_exists hI)

end Proofs.Duality
