import Theory.Incidence
import Realizations.FiniteFields.F2
import Realizations.FiniteFields.F3
import Realizations.ProjectivePlane

/-!
# Proofs.CounterModels (Layer 3 — Formal Sharpness & Boundary Obstructions)

Formally certifies why unnormalized raw homogeneous triples (`PointCoordinates F`, `LineCoordinates F`)
cannot satisfy `Theory.Incidence.ProjectivePlane` under bilinear incidence:
1. Over `F2`, the zero triple `⟨0, 0, 0⟩` violates `unique_join`.
2. Over `F3`, even non-zero scalar multiples `⟨1, 0, 0⟩ ≠ ⟨2, 0, 0⟩` violate `unique_join`.
-/

namespace Proofs.CounterModels

open Realizations
open Realizations.ProjectivePlane
open Theory.Incidence

/-- Raw `PointCoordinates F2` cannot form a `ProjectivePlane` under bilinear incidence (`⟨0,0,0⟩` obstruction). -/
theorem rawPointCoordinatesF2_not_projectivePlane :
    ¬ ∃ pp : ProjectivePlane (PointCoordinates F2) (LineCoordinates F2),
      ∀ p l, pp.incident p l ↔ incidentBool p l = true := by
  rintro ⟨pp, hInc⟩
  let p₀ : PointCoordinates F2 := ⟨0, 0, 0⟩
  let p₁ : PointCoordinates F2 := ⟨1, 0, 0⟩
  let l₁ : LineCoordinates F2 := ⟨0, 1, 0⟩
  let l₂ : LineCoordinates F2 := ⟨0, 0, 1⟩
  have hp : p₀ ≠ p₁ := by decide
  have hl : l₁ ≠ l₂ := by decide
  rcases pp.unique_join p₀ p₁ hp with ⟨l₀, _, hUniq⟩
  have h1 : l₁ = l₀ := hUniq l₁ ⟨(hInc p₀ l₁).mpr (by decide), (hInc p₁ l₁).mpr (by decide)⟩
  have h2 : l₂ = l₀ := hUniq l₂ ⟨(hInc p₀ l₂).mpr (by decide), (hInc p₁ l₂).mpr (by decide)⟩
  exact hl (h1.trans h2.symm)

/-- Raw `PointCoordinates F3` violates `unique_join` even on non-zero scalar multiples (`⟨1,0,0⟩ ≠ ⟨2,0,0⟩`). -/
theorem rawPointCoordinatesF3_not_projectivePlane :
    ¬ ∃ pp : ProjectivePlane (PointCoordinates F3) (LineCoordinates F3),
      ∀ p l, pp.incident p l ↔ incidentBool p l = true := by
  rintro ⟨pp, hInc⟩
  let p₁ : PointCoordinates F3 := ⟨1, 0, 0⟩
  let p₂ : PointCoordinates F3 := ⟨2, 0, 0⟩
  let l₁ : LineCoordinates F3 := ⟨0, 1, 0⟩
  let l₂ : LineCoordinates F3 := ⟨0, 0, 1⟩
  have hp : p₁ ≠ p₂ := by decide
  have hl : l₁ ≠ l₂ := by decide
  rcases pp.unique_join p₁ p₂ hp with ⟨l₀, _, hUniq⟩
  have h1 : l₁ = l₀ := hUniq l₁ ⟨(hInc p₁ l₁).mpr (by decide), (hInc p₂ l₁).mpr (by decide)⟩
  have h2 : l₂ = l₀ := hUniq l₂ ⟨(hInc p₁ l₂).mpr (by decide), (hInc p₂ l₂).mpr (by decide)⟩
  exact hl (h1.trans h2.symm)

end Proofs.CounterModels
