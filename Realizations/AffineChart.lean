import Realizations.ProjectivePlane

/-!
# Realizations.AffineChart

Layer 1 computable affine charts derived from `ProjectivePlane`.
Follows Semple and Kneebone Chapter I:
- Affine geometry is obtained projectively by distinguishing the line at infinity H_∞ (z = 0).
- Ordinary points are given by Cartesian coordinates (X = x/z, Y = y/z) when z ≠ 0.
- Parallelism is defined projectively: lines are parallel iff their projective meet lies on H_∞.
-/

namespace Realizations

/-- Cartesian coordinates (X, Y) in the affine chart A²(F). -/
structure AffinePoint (F : Type) where
  X : F
  Y : F
  deriving DecidableEq, Repr, Inhabited

namespace AffineChart

variable {F : Type} [DecidableEq F] [Inhabited F] [Repr F]
    [Zero F] [One F] [Add F] [Mul F] [Neg F] [Sub F] [Inv F] [Div F]
    [ComputableField F]

/-- The distinguished Line at Infinity H_∞: [0 : 0 : 1] representing the locus z = 0. -/
def lineAtInfinity : Line3 F :=
  { a := 0, b := 0, c := 1 }

/-- Test whether a homogeneous point lies on the line at infinity. -/
def isAtInfinity (p : Point3 F) : Bool :=
  ProjectivePlane.incidentBool p (lineAtInfinity (F := F))

/-- Embed an ordinary affine point (X, Y) into P²(F) as [X : Y : 1]. -/
def toProjective (p : AffinePoint F) : Point3 F :=
  { x := p.X, y := p.Y, z := 1 }

/-- Projective to Affine descent projection π : P²(F) ⇢ A²(F).
    Returns `some (X, Y)` for ordinary points (z ≠ 0), and `none` for ideal points at infinity (z = 0). -/
def toAffine (p : Point3 F) : Option (AffinePoint F) :=
  if p.z == 0 then
    none
  else
    let zInv := p.z⁻¹
    some { X := p.x * zInv, Y := p.y * zInv }

/-- Affine Parallelism Test:
    Two lines l and m are parallel in the affine chart iff their projective meet lies on H_∞. -/
def isParallel (l m : Line3 F) : Bool :=
  let intersection := ProjectivePlane.meet l m
  isAtInfinity intersection

/-- Affine line incidence: an affine point is incident with line [a : b : c] iff a*X + b*Y + c == 0. -/
def incidentAffineBool (p : AffinePoint F) (l : Line3 F) : Bool :=
  ProjectivePlane.incidentBool (toProjective p) l

end AffineChart

end Realizations
