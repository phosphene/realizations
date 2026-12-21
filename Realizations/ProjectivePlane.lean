module

public import Realizations.FiniteFields.Class

@[expose] public section

/-!
# Realizations.ProjectivePlane

Layer 1 computable homogeneous coordinates and linear geometry over `ComputableField`.
Adheres to Phosphene Lean 4 Standards & Design for Testability (DFT):
- Pure Lean 4 `Init` (zero external dependencies)
- Unindexed total record representation `PointCoordinates` and `LineCoordinates`
- Total, unbranching meet and join operations via cross-product in `Type`
- Decidable bilinear incidence predicate `incidentBool`
-/

namespace Realizations

/-- Unindexed homogeneous coordinate triple in F³. -/
structure PointCoordinates (F : Type) where
  x : F
  y : F
  z : F
  deriving DecidableEq, Repr, Inhabited

/-- Homogeneous line equation [a : b : c] representing the locus ax + by + cz = 0. -/
structure LineCoordinates (F : Type) where
  a : F
  b : F
  c : F
  deriving DecidableEq, Repr, Inhabited

namespace ProjectivePlane

variable {F : Type} [ComputableField F]

/-- Zero-test: a coordinate triple is non-zero iff not all components are zero. -/
def isNonZero (p : PointCoordinates F) : Bool :=
  !(p.x == 0 && p.y == 0 && p.z == 0)

/-- Decidable bilinear incidence: `(x, y, z)` lies on `[a : b : c]` iff `a*x + b*y + c*z == 0`. -/
def incidentBool (p : PointCoordinates F) (l : LineCoordinates F) : Bool :=
  (l.a * p.x + l.b * p.y + l.c * p.z) == 0

/-- Total join of two points via vector cross-product `p × q`. -/
def join (p q : PointCoordinates F) : LineCoordinates F :=
  { a := p.y * q.z - p.z * q.y
    b := p.z * q.x - p.x * q.z
    c := p.x * q.y - p.y * q.x }

/-- Total meet of two lines via vector cross-product `l × m`. -/
def meet (l m : LineCoordinates F) : PointCoordinates F :=
  { x := l.b * m.c - l.c * m.b
    y := l.c * m.a - l.a * m.c
    z := l.a * m.b - l.b * m.a }

/-- Collinearity test for three points: `r` is incident with `join p q`. -/
def collinearBool (p q r : PointCoordinates F) : Bool :=
  incidentBool r (join p q)

/-- Concurrence test for three lines: `meet l m` is incident with `n`. -/
def concurrentBool (l m n : LineCoordinates F) : Bool :=
  incidentBool (meet l m) n

/-- Canonical representative normalization: scales leading non-zero coordinate to `1`. -/
def normalize (p : PointCoordinates F) : Option (PointCoordinates F) :=
  if p.x != 0 then
    let inv := ComputableField.inv p.x
    some { x := 1, y := p.y * inv, z := p.z * inv }
  else if p.y != 0 then
    let inv := ComputableField.inv p.y
    some { x := 0, y := 1, z := p.z * inv }
  else if p.z != 0 then
    some { x := 0, y := 0, z := 1 }
  else
    none

/-- Exhaustive duplicate-free list of all `q² + q + 1` canonical homogeneous points in P²(F)
    via the Bruhat/Schubert cell decomposition `[0:0:1] ⊔ [0:1:z] ⊔ [1:y:z]`. -/
def allPoints (F : Type) [ComputableField F] : List (PointCoordinates F) :=
  let elts := ComputableField.all (F := F)
  PointCoordinates.mk 0 0 1 ::
    (elts.map fun z => PointCoordinates.mk 0 1 z) ++
    (elts.flatMap fun y => elts.map fun z => PointCoordinates.mk 1 y z)

/-- Exhaustive list of all canonical homogeneous lines in P²(F). -/
def allLines (F : Type) [ComputableField F] : List (LineCoordinates F) :=
  (allPoints F).map fun p => LineCoordinates.mk p.x p.y p.z

end ProjectivePlane

end Realizations
