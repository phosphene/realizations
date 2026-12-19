import Theory.Incidence
import Theory.Hierarchy
import Spec
import Realizations.FiniteFields
import Realizations.ProjectivePlane
import Realizations.Canonical
import Realizations.AffineChart

/-!
# Verify.Challenge (Frozen Public Contract Boundary — Option B)

Imports strictly `Theory/`, `Spec/`, and `Realizations/` (zero `Proofs/` imports).
Freezes both concrete soundness contracts (pinned to bilinear `incidentBool` to prevent
vacuous solutions) and sharpness counter-model contracts, discharged by `Verify.Solution`.
-/

namespace Verify.Challenge

open Realizations
open Realizations.ProjectivePlane
open Theory.Incidence

/-- Extrinsic canonical point subtype stated directly from `Realizations.Canonical`. -/
abbrev CanonicalPoint (F : Type) [ComputableField F] : Type :=
  { p : Point3 F // isCanonicalPoint p = true }

/-- Extrinsic canonical line subtype stated directly from `Realizations.Canonical`. -/
abbrev CanonicalLine (F : Type) [ComputableField F] : Type :=
  { l : Line3 F // isCanonicalLine l = true }

/-! ## Anti-Vacuity Realization Soundness Contracts -/

/-- Contract 1: ℙ²(𝔽₂) forms a `Theory.Incidence.ProjectivePlane` under exact bilinear incidence. -/
def F2ProjectivePlaneContract : Prop :=
  ∃ pp : ProjectivePlane (CanonicalPoint F2) (CanonicalLine F2),
    ∀ p l, pp.incident p l ↔ incidentBool p.val l.val = true

/-- Contract 2: ℙ²(𝔽₃) forms a `Theory.Incidence.ProjectivePlane` under exact bilinear incidence. -/
def F3ProjectivePlaneContract : Prop :=
  ∃ pp : ProjectivePlane (CanonicalPoint F3) (CanonicalLine F3),
    ∀ p l, pp.incident p l ↔ incidentBool p.val l.val = true

/-- Contract 3 (Sharpness): Raw unnormalized `Point3 F2` cannot satisfy `ProjectivePlane`. -/
def RawPoint3ObstructionContract : Prop :=
  ¬ ∃ pp : ProjectivePlane (Point3 F2) (Line3 F2),
    ∀ p l, pp.incident p l ↔ incidentBool p l = true

/-! ## Executable Touchstone Contracts -/

/-- Contract 4: The Fano Plane ℙ²(𝔽₂) has exactly 7 canonical points and 7 canonical lines. -/
def fanoCardinalityChallenge : Bool :=
  (allPoints F2).length == 7 && (allLines F2).length == 7

/-- Contract 5: In ℙ²(𝔽₂), `[0:1:0]` and `[0:1:1]` are parallel in the affine chart `H_∞ : z = 0`. -/
def affineParallelismChallenge : Bool :=
  AffineChart.isParallel (⟨0, 1, 0⟩ : Line3 F2) (⟨0, 1, 1⟩ : Line3 F2)

end Verify.Challenge
