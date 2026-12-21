module

public import Theory.Incidence
public import Realizations.FiniteFields.F2
public import Realizations.FiniteFields.F3
public import Proofs.Canonical

public section

/-!
# Proofs.CounterModels (Layer 3 — Formal Sharpness & Boundary Obstructions)

Formally certifies why unnormalized raw homogeneous triples (`rawCoordinatesIncidence F`)
cannot satisfy `Theory.Incidence.IsProjectivePlane`:
1. Over `F2`, the zero triple `⟨0, 0, 0⟩` violates `unique_join`.
2. Over `F3`, even non-zero scalar multiples `⟨1, 0, 0⟩ ≠ ⟨2, 0, 0⟩` violate `unique_join`.
-/

namespace Proofs.CounterModels

open Realizations
open Realizations.ProjectivePlane
open Theory.Incidence
open Proofs.Canonical

/-- Raw `PointCoordinates F2` cannot form a projective plane (`⟨0,0,0⟩` obstruction). -/
theorem rawPointCoordinatesF2_not_projectivePlane :
    ¬ IsProjectivePlane (rawCoordinatesIncidence F2) := fun hP => by
  let p₀ : PointCoordinates F2 := ⟨0, 0, 0⟩
  let p₁ : PointCoordinates F2 := ⟨1, 0, 0⟩
  let l₁ : LineCoordinates F2 := ⟨0, 1, 0⟩
  let l₂ : LineCoordinates F2 := ⟨0, 0, 1⟩
  have hp : p₀ ≠ p₁ := by decide
  have hl : l₁ ≠ l₂ := by decide
  rcases hP.unique_join p₀ p₁ hp with ⟨l₀, _, hUniq⟩
  have h1 : l₁ = l₀ := hUniq l₁ ⟨by decide, by decide⟩
  have h2 : l₂ = l₀ := hUniq l₂ ⟨by decide, by decide⟩
  exact hl (h1.trans h2.symm)

/-- Raw `PointCoordinates F3` violates `unique_join` even on non-zero scalar multiples (`⟨1,0,0⟩ ≠ ⟨2,0,0⟩`). -/
theorem rawPointCoordinatesF3_not_projectivePlane :
    ¬ IsProjectivePlane (rawCoordinatesIncidence F3) := fun hP => by
  let p₁ : PointCoordinates F3 := ⟨1, 0, 0⟩
  let p₂ : PointCoordinates F3 := ⟨2, 0, 0⟩
  let l₁ : LineCoordinates F3 := ⟨0, 1, 0⟩
  let l₂ : LineCoordinates F3 := ⟨0, 0, 1⟩
  have hp : p₁ ≠ p₂ := by decide
  have hl : l₁ ≠ l₂ := by decide
  rcases hP.unique_join p₁ p₂ hp with ⟨l₀, _, hUniq⟩
  have h1 : l₁ = l₀ := hUniq l₁ ⟨by decide, by decide⟩
  have h2 : l₂ = l₀ := hUniq l₂ ⟨by decide, by decide⟩
  exact hl (h1.trans h2.symm)

end Proofs.CounterModels
