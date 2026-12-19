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

/-- Canonical projective point carrier `{ p : Point3 F // isCanonicalPoint p = true }`. -/
abbrev ProjPoint (F : Type) [ComputableField F] : Type :=
  { p : Point3 F // isCanonicalPoint p = true }

/-- Canonical projective line carrier `{ l : Line3 F // isCanonicalLine l = true }`. -/
abbrev ProjLine (F : Type) [ComputableField F] : Type :=
  { l : Line3 F // isCanonicalLine l = true }

/-- Bridges a canonical coordinate universe `(pts, lns)` into a sovereign `Spec.FiniteIncidence`. -/
def mkProjSpec {F : Type} [ComputableField F]
    (pts : List (ProjPoint F)) (lns : List (ProjLine F)) :
    Spec.FiniteIncidence (ProjPoint F) (ProjLine F) where
  pts := pts
  lns := lns
  inc := fun p l => incidentBool p.val l.val

end Proofs.Canonical
