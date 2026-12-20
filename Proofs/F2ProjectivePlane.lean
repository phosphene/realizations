import Proofs.Algebra.FiniteFields
import Proofs.Projective.Plane
import Proofs.SpecSoundness

/-!
# Proofs.F2ProjectivePlane (Layer 3 — Certified `ProjectivePlane` for ℙ²(𝔽₂))

Specializes the parametric constructive `Proofs.Projective.instProjectivePlane` to 𝔽₂
(zero instance diamonds, zero `Classical.choice`) and retains a non-instance `SpecSoundness`
reflection check (`f2SpecProjectivePlane`) exercising the `Spec → Theory` bridge.
-/

namespace Proofs.F2ProjectivePlane

open Realizations
open Realizations.ProjectivePlane
open Theory.Incidence
open Proofs.Canonical
open Proofs.Algebra.FiniteFields
open Proofs.Projective

/-- Certified `Theory.Incidence.ProjectivePlane` for the Fano plane ℙ²(𝔽₂). -/
abbrev instProjectivePlaneF2 : ProjectivePlane (HomogeneousPoint F2) (HomogeneousLine F2) :=
  Proofs.Projective.instProjectivePlane (F := F2)

/-- Anti-vacuity witness: `instProjectivePlaneF2.incident` is exact bilinear incidence. -/
theorem f2_bilinear_incidence (p : HomogeneousPoint F2) (l : HomogeneousLine F2) :
    instProjectivePlaneF2.incident p l ↔ incidentBool p.val l.val = true :=
  Iff.rfl

/-- All 7 canonical homogeneous points of ℙ²(𝔽₂) (exercising `SpecSoundness`). -/
def f2HomogeneousPoints : List (HomogeneousPoint F2) :=
  [ ⟨⟨1, 0, 0⟩, by decide⟩, ⟨⟨1, 0, 1⟩, by decide⟩, ⟨⟨1, 1, 0⟩, by decide⟩,
    ⟨⟨1, 1, 1⟩, by decide⟩, ⟨⟨0, 1, 0⟩, by decide⟩, ⟨⟨0, 1, 1⟩, by decide⟩,
    ⟨⟨0, 0, 1⟩, by decide⟩ ]

/-- All 7 canonical homogeneous lines of ℙ²(𝔽₂) (exercising `SpecSoundness`). -/
def f2HomogeneousLines : List (HomogeneousLine F2) :=
  [ ⟨⟨1, 0, 0⟩, by decide⟩, ⟨⟨1, 0, 1⟩, by decide⟩, ⟨⟨1, 1, 0⟩, by decide⟩,
    ⟨⟨1, 1, 1⟩, by decide⟩, ⟨⟨0, 1, 0⟩, by decide⟩, ⟨⟨0, 1, 1⟩, by decide⟩,
    ⟨⟨0, 0, 1⟩, by decide⟩ ]

private theorem mem_f2Points (p : HomogeneousPoint F2) : p ∈ f2HomogeneousPoints := by
  rcases p with ⟨⟨x, y, z⟩, h⟩
  cases x <;> cases y <;> cases z <;> first | exact absurd h (by decide) | (simp [f2HomogeneousPoints]; decide)

private theorem mem_f2Lines (l : HomogeneousLine F2) : l ∈ f2HomogeneousLines := by
  rcases l with ⟨⟨a, b, c⟩, h⟩
  cases a <;> cases b <;> cases c <;> first | exact absurd h (by decide) | (simp [f2HomogeneousLines]; decide)

/-- Non-instance `Spec → Theory` reflection witness exercising `Proofs.SpecSoundness`. -/
@[instance_reducible]
def f2SpecProjectivePlane : ProjectivePlane (HomogeneousPoint F2) (HomogeneousLine F2) :=
  Proofs.SpecSoundness.toProjectivePlane
    (mkProjSpec f2HomogeneousPoints f2HomogeneousLines)
    ⟨⟨1, 0, 0⟩, by decide⟩ ⟨⟨0, 1, 0⟩, by decide⟩ ⟨⟨0, 0, 1⟩, by decide⟩ ⟨⟨1, 1, 1⟩, by decide⟩
    mem_f2Points mem_f2Lines (by decide)

end Proofs.F2ProjectivePlane
