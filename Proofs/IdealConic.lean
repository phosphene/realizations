module

public import Spec.Configurations
public import Realizations.Conic

@[expose] public section

/-!
# Proofs.IdealConic (Layer 3 — Certified `IDEAL-001` Circular Points & Line-Conic Trichotomy)

Certifies over ℙ²(𝔽₅) (`x² + y² - z² = 0`, pure Lean 4 `Init`, zero `Classical.choice`):
1. The two circular points at infinity `I = [1:2:0]` and `J = [1:3:0]` lie on both the
   unit conic and `H_∞ : z = 0` (`2² = 3² = -1` in 𝔽₅).
2. Explicit secant (`H_∞`, 2 meets), tangent (`[1:0:4]` at `[1:0:1]`, 1 meet), and exterior
   (`[0:1:2]`, 0 meets) lines without topological limits.
3. Exact partition of all 31 lines of ℙ²(𝔽₅): 6 tangents + 15 secants + 10 exterior = 31.
-/

namespace Proofs.IdealConic

open Spec
open Spec.FiniteIncidence
open Realizations
open Realizations.ProjectivePlane
open Realizations.AffineChart
open Realizations.Conic

/-- Sovereign `Spec.FiniteIncidence` realization of ℙ²(𝔽₅). -/
def f5PlaneSpec : FiniteIncidence (PointCoordinates F5) (LineCoordinates F5) where
  pts := allPoints F5
  lns := allLines F5
  inc := incidentBool

/-- Tangent line `x - z = 0` (`[1:0:4]`) at ordinary conic point `[1:0:1]`. -/
def f5TangentLine : LineCoordinates F5 := ⟨1, 0, 4⟩

/-- Exterior line `y + 2z = 0` (`[0:1:2]`) having zero 𝔽₅-rational meets with `x² + y² = z²`. -/
def f5ExteriorLine : LineCoordinates F5 := ⟨0, 1, 2⟩

/-- **Ledger Promotion Theorem (`IDEAL-001`):**
    Certifies the circular points `[1:2:0]` & `[1:3:0]` on `H_∞` and the exact
    secant / tangent / exterior line-conic trichotomy in ℙ²(𝔽₅). -/
theorem conic_ideal_trichotomy_f5 :
    circularPointPosF5 ≠ circularPointNegF5 ∧
    unitConicBool circularPointPosF5 = true ∧
    unitConicBool circularPointNegF5 = true ∧
    isAtInfinity circularPointPosF5 = true ∧
    isAtInfinity circularPointNegF5 = true ∧
    f5PlaneSpec.classifyConicLine unitConicBool (lineAtInfinity (F := F5)) = .secant ∧
    f5PlaneSpec.classifyConicLine unitConicBool f5TangentLine = .tangent ∧
    f5PlaneSpec.classifyConicLine unitConicBool f5ExteriorLine = .exterior ∧
    (unitConicPoints F5).length = 6 ∧
    f5PlaneSpec.conicLineCounts unitConicBool = (10, 6, 15) := by
  decide

end Proofs.IdealConic
