import Proofs.Canonical
import Proofs.SpecSoundness

/-!
# Proofs.F2ProjectivePlane (Layer 3 — Certified `ProjectivePlane` Instance for ℙ²(𝔽₂))

Constructs a genuine `Theory.Incidence.ProjectivePlane (HomogeneousPoint F2) (HomogeneousLine F2)`
whose incidence relation is definitionally `Realizations.ProjectivePlane.incidentBool`,
discharged constructively via `Proofs.SpecSoundness.toProjectivePlane`.
-/

namespace Proofs.F2ProjectivePlane

open Realizations
open Realizations.ProjectivePlane
open Theory.Incidence
open Proofs.Canonical

/-- All 7 canonical projective points of the Fano plane ℙ²(𝔽₂). -/
def f2ProjPoints : List (HomogeneousPoint F2) :=
  [ ⟨⟨1, 0, 0⟩, by decide⟩,
    ⟨⟨1, 0, 1⟩, by decide⟩,
    ⟨⟨1, 1, 0⟩, by decide⟩,
    ⟨⟨1, 1, 1⟩, by decide⟩,
    ⟨⟨0, 1, 0⟩, by decide⟩,
    ⟨⟨0, 1, 1⟩, by decide⟩,
    ⟨⟨0, 0, 1⟩, by decide⟩ ]

/-- All 7 canonical projective lines of the Fano plane ℙ²(𝔽₂). -/
def f2ProjLines : List (HomogeneousLine F2) :=
  [ ⟨⟨1, 0, 0⟩, by decide⟩,
    ⟨⟨1, 0, 1⟩, by decide⟩,
    ⟨⟨1, 1, 0⟩, by decide⟩,
    ⟨⟨1, 1, 1⟩, by decide⟩,
    ⟨⟨0, 1, 0⟩, by decide⟩,
    ⟨⟨0, 1, 1⟩, by decide⟩,
    ⟨⟨0, 0, 1⟩, by decide⟩ ]

/-- Sovereign `Spec.FiniteIncidence` realization of ℙ²(𝔽₂). -/
def f2Spec : Spec.FiniteIncidence (HomogeneousPoint F2) (HomogeneousLine F2) :=
  mkProjSpec f2ProjPoints f2ProjLines

theorem mem_f2ProjPoints (p : HomogeneousPoint F2) : p ∈ f2ProjPoints := by
  rcases p with ⟨⟨x, y, z⟩, h⟩
  cases x <;> cases y <;> cases z <;> first | exact absurd h (by decide) | (simp [f2ProjPoints]; decide)

theorem mem_f2ProjLines (l : HomogeneousLine F2) : l ∈ f2ProjLines := by
  rcases l with ⟨⟨a, b, c⟩, h⟩
  cases a <;> cases b <;> cases c <;> first | exact absurd h (by decide) | (simp [f2ProjLines]; decide)

private def f2A : HomogeneousPoint F2 := ⟨⟨1, 0, 0⟩, by decide⟩
private def f2B : HomogeneousPoint F2 := ⟨⟨0, 1, 0⟩, by decide⟩
private def f2C : HomogeneousPoint F2 := ⟨⟨0, 0, 1⟩, by decide⟩
private def f2D : HomogeneousPoint F2 := ⟨⟨1, 1, 1⟩, by decide⟩

/-- Certified `Theory.Incidence.ProjectivePlane` instance for the Fano plane ℙ²(𝔽₂). -/
instance instProjectivePlaneF2 : ProjectivePlane (HomogeneousPoint F2) (HomogeneousLine F2) :=
  Proofs.SpecSoundness.toProjectivePlane f2Spec f2A f2B f2C f2D
    mem_f2ProjPoints mem_f2ProjLines (by decide)

/-- Anti-vacuity witness: `instProjectivePlaneF2.incident` is exact bilinear incidence. -/
theorem f2_bilinear_incidence (p : HomogeneousPoint F2) (l : HomogeneousLine F2) :
    instProjectivePlaneF2.incident p l ↔ incidentBool p.val l.val = true :=
  Iff.rfl

end Proofs.F2ProjectivePlane
