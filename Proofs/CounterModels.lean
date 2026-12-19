import Theory.Incidence
import Realizations.ProjectivePlane

/-!
# Proofs.CounterModels (Layer 3 — Formal Sharpness & Boundary Obstructions)

Formally certifies why unnormalized raw homogeneous triples (`Point3 F`, `Line3 F`)
cannot satisfy `Theory.Incidence.ProjectivePlane` under bilinear incidence:
1. Over `F2`, the zero triple `⟨0, 0, 0⟩` violates `unique_join`.
2. Over `F3`, even non-zero scalar multiples `⟨1, 0, 0⟩ ≠ ⟨2, 0, 0⟩` violate `unique_join`.
-/

namespace Proofs.CounterModels

open Realizations
open Realizations.ProjectivePlane
open Theory.Incidence

/-- Raw `Point3 F2` cannot form a `ProjectivePlane` under bilinear incidence (`⟨0,0,0⟩` obstruction). -/
theorem rawPoint3F2_not_projectivePlane :
    ¬ ∃ pp : ProjectivePlane (Point3 F2) (Line3 F2),
      ∀ p l, pp.incident p l ↔ incidentBool p l = true := by
  rintro ⟨pp, hInc⟩
  let p₀ : Point3 F2 := ⟨0, 0, 0⟩
  let p₁ : Point3 F2 := ⟨1, 0, 0⟩
  let l₁ : Line3 F2 := ⟨0, 1, 0⟩
  let l₂ : Line3 F2 := ⟨0, 0, 1⟩
  have hp : p₀ ≠ p₁ := by decide
  have hl : l₁ ≠ l₂ := by decide
  rcases pp.unique_join p₀ p₁ hp with ⟨l₀, _, hUniq⟩
  have h1 : l₁ = l₀ := hUniq l₁ ⟨(hInc p₀ l₁).mpr (by decide), (hInc p₁ l₁).mpr (by decide)⟩
  have h2 : l₂ = l₀ := hUniq l₂ ⟨(hInc p₀ l₂).mpr (by decide), (hInc p₁ l₂).mpr (by decide)⟩
  exact hl (h1.trans h2.symm)

/-- Raw `Point3 F3` violates `unique_join` even on non-zero scalar multiples (`⟨1,0,0⟩ ≠ ⟨2,0,0⟩`). -/
theorem rawPoint3F3_not_projectivePlane :
    ¬ ∃ pp : ProjectivePlane (Point3 F3) (Line3 F3),
      ∀ p l, pp.incident p l ↔ incidentBool p l = true := by
  rintro ⟨pp, hInc⟩
  let p₁ : Point3 F3 := ⟨1, 0, 0⟩
  let p₂ : Point3 F3 := ⟨2, 0, 0⟩
  let l₁ : Line3 F3 := ⟨0, 1, 0⟩
  let l₂ : Line3 F3 := ⟨0, 0, 1⟩
  have hp : p₁ ≠ p₂ := by decide
  have hl : l₁ ≠ l₂ := by decide
  rcases pp.unique_join p₁ p₂ hp with ⟨l₀, _, hUniq⟩
  have h1 : l₁ = l₀ := hUniq l₁ ⟨(hInc p₁ l₁).mpr (by decide), (hInc p₂ l₁).mpr (by decide)⟩
  have h2 : l₂ = l₀ := hUniq l₂ ⟨(hInc p₁ l₂).mpr (by decide), (hInc p₂ l₂).mpr (by decide)⟩
  exact hl (h1.trans h2.symm)

end Proofs.CounterModels
