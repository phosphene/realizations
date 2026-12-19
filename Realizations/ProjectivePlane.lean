import Realizations.FiniteFields

/-!
# Realizations.ProjectivePlane

Layer 1 computable homogeneous coordinates and linear geometry over `ComputableField`.
Adheres to Phosphene Lean 4 Standards & Design for Testability (DFT):
- Extrinsic contracts over intrinsic quotients
- Unindexed total record representation `Point3` and `Line3`
- Total, unbranching meet and join operations via cross-product in `Type`
- Decidable bilinear incidence predicate `incidentBool`
- Zero tactic or proof terms in this computational Layer 1 definition file
-/

namespace Realizations

/-- Unindexed homogeneous coordinate triple in F³. -/
structure Point3 (F : Type) where
  x : F
  y : F
  z : F
  deriving DecidableEq, Repr, Inhabited

/-- Homogeneous line equation [a : b : c] representing the locus ax + by + cz = 0. -/
structure Line3 (F : Type) where
  a : F
  b : F
  c : F
  deriving DecidableEq, Repr, Inhabited

namespace ProjectivePlane

variable {F : Type} [DecidableEq F] [Inhabited F] [Repr F]
    [Zero F] [One F] [Add F] [Mul F] [Neg F] [Sub F] [Inv F] [Div F]
    [ComputableField F]

/-- Zero-test: A coordinate triple is non-zero iff not all components are zero. -/
def isNonZero (p : Point3 F) : Bool :=
  !(p.x == 0 && p.y == 0 && p.z == 0)

/-- Decidable Bilinear Incidence:
    Point (x, y, z) is incident with Line [a : b : c] iff a*x + b*y + c*z == 0. -/
def incidentBool (p : Point3 F) (l : Line3 F) : Bool :=
  (l.a * p.x + l.b * p.y + l.c * p.z) == 0

/-- Total Join of two points:
    Computes the line passing through p and q via the vector cross-product p × q. -/
def join (p q : Point3 F) : Line3 F :=
  { a := p.y * q.z - p.z * q.y
    b := p.z * q.x - p.x * q.z
    c := p.x * q.y - p.y * q.x }

/-- Total Meet of two lines:
    Computes the intersection point of lines l and m via the vector cross-product l × m.
    Resolves the Euclidean parallel case-split algebraically: two lines ALWAYS meet in P². -/
def meet (l m : Line3 F) : Point3 F :=
  { x := l.b * m.c - l.c * m.b
    y := l.c * m.a - l.a * m.c
    z := l.a * m.b - l.b * m.a }

/-- Collinearity test for three points:
    Points p, q, r are collinear iff r is incident with the join of p and q. -/
def collinearBool (p q r : Point3 F) : Bool :=
  incidentBool r (join p q)

/-- Concurrence test for three lines:
    Lines l, m, n are concurrent iff the meet of l and m is incident with n. -/
def concurrentBool (l m n : Line3 F) : Bool :=
  incidentBool (meet l m) n

/-- Canonical representative normalization for finite fields:
    Scales coordinate triple so that the leading non-zero coordinate is 1. -/
def normalize (p : Point3 F) : Option (Point3 F) :=
  if p.x != 0 then
    let inv := p.x⁻¹
    some { x := 1, y := p.y * inv, z := p.z * inv }
  else if p.y != 0 then
    let inv := p.y⁻¹
    some { x := 0, y := 1, z := p.z * inv }
  else if p.z != 0 then
    some { x := 0, y := 0, z := 1 }
  else
    none

/-- Exhaustive list of all valid homogeneous points in P²(F). -/
def allPoints (F : Type) [DecidableEq F] [Inhabited F] [Repr F]
    [Zero F] [One F] [Add F] [Mul F] [Neg F] [Sub F] [Inv F] [Div F]
    [ComputableField F] : List (Point3 F) :=
  let elts := ComputableField.all (F := F)
  let raw := elts.flatMap fun x => elts.flatMap fun y => elts.map fun z => Point3.mk x y z
  raw.filterMap normalize |>.eraseDups

/-- Exhaustive list of all valid homogeneous lines in P²(F). -/
def allLines (F : Type) [DecidableEq F] [Inhabited F] [Repr F]
    [Zero F] [One F] [Add F] [Mul F] [Neg F] [Sub F] [Inv F] [Div F]
    [ComputableField F] : List (Line3 F) :=
  let pts := allPoints F
  pts.map fun p => Line3.mk p.x p.y p.z

end ProjectivePlane

end Realizations
