import Theory.Incidence
import Theory.Hierarchy
import Theory.Configurations
import Spec
import Realizations.FiniteFields
import Realizations.ProjectivePlane
import Realizations.Canonical
import Realizations.AffineChart

/-!
# Verify.Challenge (Frozen Public Contract Boundary — Option B)

Imports strictly `Theory/`, `Spec/`, and `Realizations/` (zero `Proofs/` imports).
Freezes:
1. Purely synthetic contracts (`Theory/`): general duality & Playfair's axiom.
2. Anti-vacuity realization soundness contracts (`Theory/` + `Realizations/`): certified
   `F2`/`F3` `ProjectivePlane` instances, raw `Point3` sharpness obstruction, and complete
   two-sided syntactic independence of Fano's axiom.
3. Executable touchstone contracts.
-/

namespace Verify.Challenge

open Realizations
open Realizations.ProjectivePlane
open Theory.Incidence
open Theory.Hierarchy
open Theory.Configurations

/-- Extrinsic canonical point subtype stated directly from `Realizations.Canonical`. -/
abbrev CanonicalPoint (F : Type) [ComputableField F] : Type :=
  { p : Point3 F // isCanonicalPoint p = true }

/-- Extrinsic canonical line subtype stated directly from `Realizations.Canonical`. -/
abbrev CanonicalLine (F : Type) [ComputableField F] : Type :=
  { l : Line3 F // isCanonicalLine l = true }

/-! ## Purely Synthetic Contracts (`Theory/` Only) -/

/-- Contract 1 (Synthetic Duality): Every `ProjectivePlane Point Line` induces a dual
    `ProjectivePlane Line Point` with exact transposed incidence. -/
def SyntheticDualityContract : Prop :=
  ∀ (Point Line : Type) [pp : ProjectivePlane Point Line],
    ∃ dp : ProjectivePlane Line Point, ∀ l p, dp.incident l p ↔ pp.incident p l

/-- Contract 2 (Synthetic Playfair): Every affine descent of any `ProjectivePlane` satisfies
    Playfair's unique-parallel postulate. -/
def SyntheticPlayfairContract : Prop :=
  ∀ (Point Line : Type) [ProjectivePlane Point Line] (d : AffineDescent Point Line)
    (l : d.AffineLine) (p : d.AffinePoint),
    ¬ d.affineIncident p l →
    ExistsUnique (fun m : d.AffineLine => d.affineIncident p m ∧ d.parallel l m)

/-! ## Anti-Vacuity Realization Soundness & Independence Contracts -/

/-- Contract 3: ℙ²(𝔽₂) forms a `ProjectivePlane` under exact bilinear incidence. -/
def F2ProjectivePlaneContract : Prop :=
  ∃ pp : ProjectivePlane (CanonicalPoint F2) (CanonicalLine F2),
    ∀ p l, pp.incident p l ↔ incidentBool p.val l.val = true

/-- Contract 4: ℙ²(𝔽₃) forms a `ProjectivePlane` under exact bilinear incidence. -/
def F3ProjectivePlaneContract : Prop :=
  ∃ pp : ProjectivePlane (CanonicalPoint F3) (CanonicalLine F3),
    ∀ p l, pp.incident p l ↔ incidentBool p.val l.val = true

/-- Contract 5 (Sharpness): Raw unnormalized `Point3 F2` cannot satisfy `ProjectivePlane`. -/
def RawPoint3ObstructionContract : Prop :=
  ¬ ∃ pp : ProjectivePlane (Point3 F2) (Line3 F2),
    ∀ p l, pp.incident p l ↔ incidentBool p l = true

/-- Contract 6 (Two-Sided Syntactic Independence): Fano's axiom fails in ℙ²(𝔽₂) and holds
    universally in ℙ²(𝔽₃) under exact bilinear incidence. -/
def FanoIndependenceContract : Prop :=
  ∃ (pp2 : ProjectivePlane (CanonicalPoint F2) (CanonicalLine F2))
    (pp3 : ProjectivePlane (CanonicalPoint F3) (CanonicalLine F3)),
    (∀ p l, pp2.incident p l ↔ incidentBool p.val l.val = true) ∧
    (∀ p l, pp3.incident p l ↔ incidentBool p.val l.val = true) ∧
    ¬ @FanoAxiom _ _ pp2.toIncidenceStructure ∧
      @FanoAxiom _ _ pp3.toIncidenceStructure

/-! ## Executable Touchstone Contracts -/

/-- Contract 7: The Fano Plane ℙ²(𝔽₂) has exactly 7 canonical points and 7 canonical lines. -/
def fanoCardinalityChallenge : Bool :=
  (allPoints F2).length == 7 && (allLines F2).length == 7

/-- Contract 8: In ℙ²(𝔽₂), `[0:1:0]` and `[0:1:1]` are parallel in the affine chart `H_∞ : z = 0`. -/
def affineParallelismChallenge : Bool :=
  AffineChart.isParallel (⟨0, 1, 0⟩ : Line3 F2) (⟨0, 1, 1⟩ : Line3 F2)

end Verify.Challenge
