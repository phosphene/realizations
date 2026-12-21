module

public import Realizations.ProjectivePlane

@[expose] public section

/-!
# Realizations.AffineChart

Layer 1 computable affine charts derived from `ProjectivePlane` in pure Lean 4 `Init`.
Follows Semple and Kneebone Chapter I:
- Affine geometry is obtained projectively by distinguishing the line at infinity H_∞ (`z = 0`).
- Ordinary points have Cartesian coordinates `(X = x/z, Y = y/z)` when `z ≠ 0`.
- Two lines are parallel iff their projective meet lies on H_∞.
-/

namespace Realizations

/-- Cartesian coordinates `(X, Y)` in the affine chart A²(F). -/
structure AffinePoint (F : Type) where
  X : F
  Y : F
  deriving DecidableEq, Repr, Inhabited

namespace AffineChart

variable {F : Type} [ComputableField F]

/-- The distinguished Line at Infinity H_∞: `[0 : 0 : 1]` representing `z = 0`. -/
def lineAtInfinity : LineCoordinates F :=
  { a := 0, b := 0, c := 1 }

/-- Test whether a homogeneous point lies on the line at infinity. -/
def isAtInfinity (p : PointCoordinates F) : Bool :=
  ProjectivePlane.incidentBool p (lineAtInfinity (F := F))

/-- Embed an ordinary affine point `(X, Y)` into P²(F) as `[X : Y : 1]`. -/
def toProjective (p : AffinePoint F) : PointCoordinates F :=
  { x := p.X, y := p.Y, z := 1 }

/-- Projective-to-affine descent projection `π : P²(F) ⇢ A²(F)`.
    Returns `some (X, Y)` for ordinary points (`z ≠ 0`), `none` for ideal points (`z = 0`). -/
def toAffine (p : PointCoordinates F) : Option (AffinePoint F) :=
  if p.z == 0 then
    none
  else
    let zInv := ComputableField.inv p.z
    some { X := p.x * zInv, Y := p.y * zInv }

/-- Affine parallelism test: two lines are parallel iff their projective meet lies on H_∞. -/
def isParallel (l m : LineCoordinates F) : Bool :=
  isAtInfinity (ProjectivePlane.meet l m)

/-- Affine line incidence: `(X, Y)` is incident with `[a : b : c]` iff `a*X + b*Y + c == 0`. -/
def incidentAffineBool (p : AffinePoint F) (l : LineCoordinates F) : Bool :=
  ProjectivePlane.incidentBool (toProjective p) l

end AffineChart

end Realizations
