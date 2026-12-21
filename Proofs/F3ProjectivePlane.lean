import Proofs.Algebra.FiniteFields
import Proofs.Projective.Plane

/-!
# Proofs.F3ProjectivePlane (Layer 3 — Certified `ProjectivePlane` for ℙ²(𝔽₃) & ℙ²(𝔽₅))

Specializes the parametric constructive `Proofs.Projective.instProjectivePlane` to 𝔽₃ and 𝔽₅
(zero `by decide` enumeration, zero `Classical.choice`, exact bilinear incidence).
-/

namespace Proofs.F3ProjectivePlane

open Realizations
open Realizations.ProjectivePlane
open Theory.Incidence
open Proofs.Canonical
open Proofs.Algebra.FiniteFields
open Proofs.Projective

/-- Certified `Theory.Incidence.ProjectivePlane` for ℙ²(𝔽₃). -/
abbrev instProjectivePlaneF3 : ProjectivePlane (HomogeneousPoint F3) (HomogeneousLine F3) :=
  Proofs.Projective.instProjectivePlane (F := F3)

/-- Anti-vacuity witness: `instProjectivePlaneF3.incident` is exact bilinear incidence. -/
theorem f3_bilinear_incidence (p : HomogeneousPoint F3) (l : HomogeneousLine F3) :
    instProjectivePlaneF3.incident p l ↔ incidentBool p.val l.val = true :=
  Iff.rfl

/-- Certified `Theory.Incidence.ProjectivePlane` for ℙ²(𝔽₅) (31 points, 31 lines). -/
abbrev instProjectivePlaneF5 : ProjectivePlane (HomogeneousPoint F5) (HomogeneousLine F5) :=
  Proofs.Projective.instProjectivePlane (F := F5)

/-- Anti-vacuity witness: `instProjectivePlaneF5.incident` is exact bilinear incidence. -/
theorem f5_bilinear_incidence (p : HomogeneousPoint F5) (l : HomogeneousLine F5) :
    instProjectivePlaneF5.incident p l ↔ incidentBool p.val l.val = true :=
  Iff.rfl

end Proofs.F3ProjectivePlane
