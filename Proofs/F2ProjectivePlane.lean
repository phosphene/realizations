module

public import Theory.Incidence
public import Realizations.FiniteFields.F2
public import Proofs.Canonical
import Proofs.Algebra.FiniteFields
import Proofs.Projective.Plane
import Proofs.SpecSoundness

public section

/-!
# Proofs.F2ProjectivePlane (Layer 3 — Certified `IsProjectivePlane` for ℙ²(𝔽₂))

Specializes `Proofs.Projective.homogeneousIncidence_isProjectivePlane` to 𝔽₂
(zero `Classical.choice`) and retains a `SpecSoundness` reflection theorem
(`f2_spec_isProjectivePlane`) exercising the `Spec → Theory` bridge.
-/

namespace Proofs.F2ProjectivePlane

open Realizations
open Realizations.ProjectivePlane
open Theory.Incidence
open Proofs.Canonical
open Proofs.Algebra.FiniteFields
open Proofs.Projective

/-- Certified `IsProjectivePlane` for the Fano plane ℙ²(𝔽₂). -/
theorem f2_isProjectivePlane : IsProjectivePlane (homogeneousIncidence F2) :=
  homogeneousIncidence_isProjectivePlane (F := F2)

/-- All 7 canonical homogeneous points of ℙ²(𝔽₂) (exercising `SpecSoundness`). -/
private def f2HomogeneousPoints : List (HomogeneousPoint F2) :=
  [ ⟨⟨1, 0, 0⟩, by decide⟩, ⟨⟨1, 0, 1⟩, by decide⟩, ⟨⟨1, 1, 0⟩, by decide⟩,
    ⟨⟨1, 1, 1⟩, by decide⟩, ⟨⟨0, 1, 0⟩, by decide⟩, ⟨⟨0, 1, 1⟩, by decide⟩,
    ⟨⟨0, 0, 1⟩, by decide⟩ ]

/-- All 7 canonical homogeneous lines of ℙ²(𝔽₂) (exercising `SpecSoundness`). -/
private def f2HomogeneousLines : List (HomogeneousLine F2) :=
  [ ⟨⟨1, 0, 0⟩, by decide⟩, ⟨⟨1, 0, 1⟩, by decide⟩, ⟨⟨1, 1, 0⟩, by decide⟩,
    ⟨⟨1, 1, 1⟩, by decide⟩, ⟨⟨0, 1, 0⟩, by decide⟩, ⟨⟨0, 1, 1⟩, by decide⟩,
    ⟨⟨0, 0, 1⟩, by decide⟩ ]

private theorem mem_f2Points (p : HomogeneousPoint F2) : p ∈ f2HomogeneousPoints := by
  rcases p with ⟨⟨x, y, z⟩, h⟩
  cases x <;> cases y <;> cases z <;> first | exact absurd h (by decide) | (simp [f2HomogeneousPoints]; decide)

private theorem mem_f2Lines (l : HomogeneousLine F2) : l ∈ f2HomogeneousLines := by
  rcases l with ⟨⟨a, b, c⟩, h⟩
  cases a <;> cases b <;> cases c <;> first | exact absurd h (by decide) | (simp [f2HomogeneousLines]; decide)

/-- `Spec → Theory` reflection witness exercising `Proofs.SpecSoundness` on ℙ²(𝔽₂). -/
theorem f2_spec_isProjectivePlane : IsProjectivePlane (homogeneousIncidence F2) :=
  Proofs.SpecSoundness.isProjectivePlane_of_check
    (mkProjSpec f2HomogeneousPoints f2HomogeneousLines)
    ⟨⟨1, 0, 0⟩, by decide⟩ ⟨⟨0, 1, 0⟩, by decide⟩ ⟨⟨0, 0, 1⟩, by decide⟩ ⟨⟨1, 1, 1⟩, by decide⟩
    mem_f2Points mem_f2Lines (by decide)

end Proofs.F2ProjectivePlane
