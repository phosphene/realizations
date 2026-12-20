import Proofs.Canonical
import Proofs.SpecSoundness

/-!
# Proofs.F3ProjectivePlane (Layer 3 — Certified `ProjectivePlane` Instance for ℙ²(𝔽₃))

Constructs a genuine `Theory.Incidence.ProjectivePlane (HomogeneousPoint F3) (HomogeneousLine F3)`
whose incidence relation is definitionally `Realizations.ProjectivePlane.incidentBool`,
discharged constructively via `Proofs.SpecSoundness.toProjectivePlane`.
-/

namespace Proofs.F3ProjectivePlane

open Realizations
open Realizations.ProjectivePlane
open Theory.Incidence
open Proofs.Canonical

/-- All 13 canonical projective points of ℙ²(𝔽₃). -/
def f3ProjPoints : List (HomogeneousPoint F3) :=
  [ ⟨⟨1, 0, 0⟩, by decide⟩, ⟨⟨1, 0, 1⟩, by decide⟩, ⟨⟨1, 0, 2⟩, by decide⟩,
    ⟨⟨1, 1, 0⟩, by decide⟩, ⟨⟨1, 1, 1⟩, by decide⟩, ⟨⟨1, 1, 2⟩, by decide⟩,
    ⟨⟨1, 2, 0⟩, by decide⟩, ⟨⟨1, 2, 1⟩, by decide⟩, ⟨⟨1, 2, 2⟩, by decide⟩,
    ⟨⟨0, 1, 0⟩, by decide⟩, ⟨⟨0, 1, 1⟩, by decide⟩, ⟨⟨0, 1, 2⟩, by decide⟩,
    ⟨⟨0, 0, 1⟩, by decide⟩ ]

/-- All 13 canonical projective lines of ℙ²(𝔽₃). -/
def f3ProjLines : List (HomogeneousLine F3) :=
  [ ⟨⟨1, 0, 0⟩, by decide⟩, ⟨⟨1, 0, 1⟩, by decide⟩, ⟨⟨1, 0, 2⟩, by decide⟩,
    ⟨⟨1, 1, 0⟩, by decide⟩, ⟨⟨1, 1, 1⟩, by decide⟩, ⟨⟨1, 1, 2⟩, by decide⟩,
    ⟨⟨1, 2, 0⟩, by decide⟩, ⟨⟨1, 2, 1⟩, by decide⟩, ⟨⟨1, 2, 2⟩, by decide⟩,
    ⟨⟨0, 1, 0⟩, by decide⟩, ⟨⟨0, 1, 1⟩, by decide⟩, ⟨⟨0, 1, 2⟩, by decide⟩,
    ⟨⟨0, 0, 1⟩, by decide⟩ ]

/-- Sovereign `Spec.FiniteIncidence` realization of ℙ²(𝔽₃). -/
def f3Spec : Spec.FiniteIncidence (HomogeneousPoint F3) (HomogeneousLine F3) :=
  mkProjSpec f3ProjPoints f3ProjLines

theorem mem_f3ProjPoints (p : HomogeneousPoint F3) : p ∈ f3ProjPoints := by
  rcases p with ⟨⟨x, y, z⟩, h⟩
  cases x <;> cases y <;> cases z <;> first | exact absurd h (by decide) | (simp [f3ProjPoints]; decide)

theorem mem_f3ProjLines (l : HomogeneousLine F3) : l ∈ f3ProjLines := by
  rcases l with ⟨⟨a, b, c⟩, h⟩
  cases a <;> cases b <;> cases c <;> first | exact absurd h (by decide) | (simp [f3ProjLines]; decide)

private def f3A : HomogeneousPoint F3 := ⟨⟨1, 0, 0⟩, by decide⟩
private def f3B : HomogeneousPoint F3 := ⟨⟨0, 1, 0⟩, by decide⟩
private def f3C : HomogeneousPoint F3 := ⟨⟨0, 0, 1⟩, by decide⟩
private def f3D : HomogeneousPoint F3 := ⟨⟨1, 1, 1⟩, by decide⟩

/-- Certified `Theory.Incidence.ProjectivePlane` instance for ℙ²(𝔽₃). -/
instance instProjectivePlaneF3 : ProjectivePlane (HomogeneousPoint F3) (HomogeneousLine F3) :=
  Proofs.SpecSoundness.toProjectivePlane f3Spec f3A f3B f3C f3D
    mem_f3ProjPoints mem_f3ProjLines (by decide)

/-- Anti-vacuity witness: `instProjectivePlaneF3.incident` is exact bilinear incidence. -/
theorem f3_bilinear_incidence (p : HomogeneousPoint F3) (l : HomogeneousLine F3) :
    instProjectivePlaneF3.incident p l ↔ incidentBool p.val l.val = true :=
  Iff.rfl

end Proofs.F3ProjectivePlane
