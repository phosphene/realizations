module

public import Realizations.ProjectivePlane

@[expose] public section

/-!
# Realizations.Canonical (Layer 1c — Proof-Free Canonical Predicates & Duality Ops)

Follows AWS Cedar's `Cedar/Spec` discipline: 100% pure `Type` functions and `Bool`/`Option`
predicates with ZERO `Prop` fields, ZERO proof terms, and ZERO tactics.
Extrinsic proof-carrying subtypes (`{ p // isCanonicalPoint p = true }`) live strictly in
Layer 3 (`Proofs/`) and frozen contracts (`Verify/Challenge.lean`).
-/

namespace Realizations.ProjectivePlane

variable {F : Type} [ComputableField F]

/-- Decidable canonical-representative predicate for homogeneous points:
    leading non-zero coordinate is `1` (`[1:y:z]`, `[0:1:z]`, or `[0:0:1]`). -/
def isCanonicalPoint (p : PointCoordinates F) : Bool :=
  (p.x == 1) || (p.x == 0 && p.y == 1) || (p.x == 0 && p.y == 0 && p.z == 1)

/-- Decidable canonical-representative predicate for homogeneous lines. -/
def isCanonicalLine (l : LineCoordinates F) : Bool :=
  (l.a == 1) || (l.a == 0 && l.b == 1) || (l.a == 0 && l.b == 0 && l.c == 1)

/-- Canonical representative normalization for homogeneous lines. -/
def normalizeLine (l : LineCoordinates F) : Option (LineCoordinates F) :=
  (normalize ⟨l.a, l.b, l.c⟩).map fun p => ⟨p.x, p.y, p.z⟩

/-- Canonical algebraic join: returns normalized `p × q` (or `none` if `p` and `q` are dependent). -/
def canonicalJoin (p q : PointCoordinates F) : Option (LineCoordinates F) :=
  normalizeLine (join p q)

/-- Canonical algebraic meet: returns normalized `l × m` (or `none` if `l` and `m` are dependent). -/
def canonicalMeet (l m : LineCoordinates F) : Option (PointCoordinates F) :=
  normalize (meet l m)

/-- Coordinate duality map: reinterprets homogeneous point `[x:y:z]` as dual line `[x:y:z]`. -/
def dualPoint (p : PointCoordinates F) : LineCoordinates F :=
  ⟨p.x, p.y, p.z⟩

/-- Coordinate duality map: reinterprets homogeneous line `[a:b:c]` as dual point `[a:b:c]`. -/
def dualLine (l : LineCoordinates F) : PointCoordinates F :=
  ⟨l.a, l.b, l.c⟩

end Realizations.ProjectivePlane
