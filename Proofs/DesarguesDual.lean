import Theory.Desargues
import Proofs.Duality

/-!
# Proofs.DesarguesDual (Layer 3 — Purely Synthetic Duality Transfer of Desargues)

Demonstrates Avigad's syntactic duality principle in action (pure Lean 4 `Init`, zero
coordinates): using `Proofs.Duality.dualProjectivePlane`, the dual (converse) of
Desargues's axiom is definitionally `DesarguesAxiom` on the dual projective plane.
-/

namespace Proofs.DesarguesDual

open Theory.Incidence
open Theory.Desargues
open Proofs.Duality

/-- `DualDesarguesAxiom` on `(Point, Line)` is definitionally `DesarguesAxiom` on
    `dualProjectivePlane Point Line`. -/
theorem dualDesargues_iff_desargues_on_dual (Point Line : Type) [ProjectivePlane Point Line] :
    DualDesarguesAxiom Point Line ↔
      @DesarguesAxiom Line Point (dualProjectivePlane Point Line).toIncidenceStructure :=
  Iff.rfl

/-- Applying `DualDesarguesAxiom` twice recovers `DesarguesAxiom` identically. -/
theorem dualDesargues_involutive (Point Line : Type) [ProjectivePlane Point Line] :
    @DualDesarguesAxiom Line Point (dualProjectivePlane Point Line).toIncidenceStructure ↔
      DesarguesAxiom Point Line :=
  Iff.rfl

/-- Universal duality transfer: any theorem establishing `DesarguesAxiom` for every
    `ProjectivePlane` in a duality-closed class immediately yields `DualDesarguesAxiom`. -/
theorem dualDesargues_of_universal
    (hUniv : ∀ (P L : Type) [ProjectivePlane P L], DesarguesAxiom P L)
    (Point Line : Type) [ProjectivePlane Point Line] :
    DualDesarguesAxiom Point Line :=
  @hUniv Line Point (dualProjectivePlane Point Line)

end Proofs.DesarguesDual
