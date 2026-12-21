module

public import Theory.Desargues
import Proofs.Duality

public section

/-!
# Proofs.DesarguesDual (Layer 3 — Purely Synthetic Duality Transfer of Desargues)

Demonstrates Avigad's syntactic duality principle in action (pure Lean 4 `Init`, zero
coordinates): `DualDesarguesAxiom I` is definitionally `DesarguesAxiom I.dual`, and
applying it twice recovers `DesarguesAxiom I` identically.
-/

namespace Proofs.DesarguesDual

open Theory.Incidence
open Theory.Desargues
open Proofs.Duality

/-- `DualDesarguesAxiom I` is definitionally `DesarguesAxiom I.dual`. -/
theorem dualDesargues_iff_desargues_on_dual (I : IncidenceStructure) :
    DualDesarguesAxiom I ↔ DesarguesAxiom I.dual :=
  Iff.rfl

/-- Applying `DualDesarguesAxiom` twice recovers `DesarguesAxiom` identically. -/
theorem dualDesargues_involutive (I : IncidenceStructure) :
    DualDesarguesAxiom I.dual ↔ DesarguesAxiom I :=
  Iff.rfl

/-- Universal duality transfer: any theorem establishing `DesarguesAxiom` for every
    projective plane immediately yields `DualDesarguesAxiom`. -/
theorem dualDesargues_of_universal
    (hUniv : ∀ J : IncidenceStructure, IsProjectivePlane J → DesarguesAxiom J)
    {I : IncidenceStructure} (hI : IsProjectivePlane I) :
    DualDesarguesAxiom I :=
  hUniv I.dual (dual_isProjectivePlane hI)

end Proofs.DesarguesDual
