import Spec.Incidence
import Realizations.Canonical

/-!
# Proofs.Canonical (Layer 3 — Extrinsic Canonical Projective Subtypes)

Following AWS Cedar's `Cedar/Thm/` discipline: proof-carrying subtypes live strictly in
Layer 3 (`Proofs/`), keeping `Realizations/` 100% proof-free `Type` code.
-/

namespace Proofs.Canonical

open Realizations
open Realizations.ProjectivePlane

/-- Canonical projective point carrier `{ p : PointCoordinates F // isCanonicalPoint p = true }`. -/
abbrev HomogeneousPoint (F : Type) [ComputableField F] : Type :=
  { p : PointCoordinates F // isCanonicalPoint p = true }

/-- Canonical projective line carrier `{ l : LineCoordinates F // isCanonicalLine l = true }`. -/
abbrev HomogeneousLine (F : Type) [ComputableField F] : Type :=
  { l : LineCoordinates F // isCanonicalLine l = true }

/-- Exact canonical duality correlation `HomogeneousPoint F → HomogeneousLine F`. -/
def dualHomogeneousPoint {F : Type} [ComputableField F] (p : HomogeneousPoint F) : HomogeneousLine F :=
  ⟨dualPoint p.val, p.property⟩

/-- Exact canonical duality correlation `HomogeneousLine F → HomogeneousPoint F`. -/
def dualHomogeneousLine {F : Type} [ComputableField F] (l : HomogeneousLine F) : HomogeneousPoint F :=
  ⟨dualLine l.val, l.property⟩

/-- Bridges a canonical coordinate universe `(pts, lns)` into a sovereign `Spec.FiniteIncidence`. -/
def mkProjSpec {F : Type} [ComputableField F]
    (pts : List (HomogeneousPoint F)) (lns : List (HomogeneousLine F)) :
    Spec.FiniteIncidence (HomogeneousPoint F) (HomogeneousLine F) where
  pts := pts
  lns := lns
  inc := fun p l => incidentBool p.val l.val

end Proofs.Canonical
