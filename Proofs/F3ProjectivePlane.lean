module

public import Theory.Incidence
public import Realizations.FiniteFields.F3
public import Realizations.FiniteFields.F5
public import Proofs.Canonical
import Proofs.Algebra.FiniteFields
import Proofs.Projective.Plane

public section

/-!
# Proofs.F3ProjectivePlane (Layer 3 — Certified `IsProjectivePlane` for ℙ²(𝔽₃) & ℙ²(𝔽₅))

Specializes `Proofs.Projective.homogeneousIncidence_isProjectivePlane` to 𝔽₃ and 𝔽₅
(zero `by decide` enumeration, zero `Classical.choice`, exact bilinear incidence).
-/

namespace Proofs.F3ProjectivePlane

open Realizations
open Theory.Incidence
open Proofs.Canonical
open Proofs.Algebra.FiniteFields
open Proofs.Projective

/-- Certified `IsProjectivePlane` for ℙ²(𝔽₃) (13 points, 13 lines). -/
theorem f3_isProjectivePlane : IsProjectivePlane (homogeneousIncidence F3) :=
  homogeneousIncidence_isProjectivePlane (F := F3)

/-- Certified `IsProjectivePlane` for ℙ²(𝔽₅) (31 points, 31 lines). -/
theorem f5_isProjectivePlane : IsProjectivePlane (homogeneousIncidence F5) :=
  homogeneousIncidence_isProjectivePlane (F := F5)

end Proofs.F3ProjectivePlane
