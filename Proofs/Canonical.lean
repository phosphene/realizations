module

public import Theory.Incidence
public import Spec.Incidence
public import Realizations.Canonical

@[expose] public section

/-!
# Proofs.Canonical (Layer 3 — Extrinsic Canonical Carriers & Plain-Data Incidence Values)

Following AWS Cedar's `Cedar/Thm/` discipline and the Plain-Data Law: proof-carrying
subtypes (`HomogeneousPoint`, `HomogeneousLine`) and bundled plain-data
`Theory.Incidence.IncidenceStructure` values (`homogeneousIncidence`, `rawCoordinatesIncidence`)
live strictly in Layer 3 (`Proofs/`), keeping `Realizations/` 100% proof-free `Type` code.
-/

namespace Proofs.Canonical

open Realizations
open Realizations.ProjectivePlane
open Theory.Incidence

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

/-- Plain-data bundled `IncidenceStructure` for ℙ²(F) under exact bilinear incidence
    (zero entangled axiom proofs). -/
abbrev homogeneousIncidence (F : Type) [ComputableField F] : IncidenceStructure where
  Point := HomogeneousPoint F
  Line := HomogeneousLine F
  incident p l := incidentBool p.val l.val = true

/-- Plain-data bundled `IncidenceStructure` on raw unnormalized coordinate triples
    (counter-model carrier demonstrating why canonical normalization is required). -/
abbrev rawCoordinatesIncidence (F : Type) [ComputableField F] : IncidenceStructure where
  Point := PointCoordinates F
  Line := LineCoordinates F
  incident p l := incidentBool p l = true

/-- Bridges a canonical coordinate universe `(pts, lns)` into a sovereign `Spec.FiniteIncidence`. -/
def mkProjSpec {F : Type} [ComputableField F]
    (pts : List (HomogeneousPoint F)) (lns : List (HomogeneousLine F)) :
    Spec.FiniteIncidence (HomogeneousPoint F) (HomogeneousLine F) where
  pts := pts
  lns := lns
  inc := fun p l => incidentBool p.val l.val

end Proofs.Canonical
