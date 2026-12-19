import Batteries
import Theory.Incidence

/-!
# Projective Hierarchy and Affine Descent

Following Semple & Kneebone (*Algebraic Projective Geometry*, 1952), geometries form
a hierarchy where lower geometries (affine, Euclidean) are obtained from the supreme
projective geometry by distinguishing invariant substructures ("ideal elements").

In this module:
1. `ProjectiveLayer` classifies the stratum in the hierarchy.
2. `AffineDescent` constructs an affine plane from a projective plane by distinguishing
   an ideal line of infinity $H_\infty$ (`idealLine`), without destroying the ambient
   projective universe.
3. Two affine lines are parallel if and only if their projective extensions intersect
   at an ideal point on $H_\infty$.

This provides the exact synthetic counterpart to touchstone `DESCENT-001`.
-/

namespace Theory.Hierarchy

open Theory.Incidence

/-- The strata of the Projective Hierarchy. -/
inductive ProjectiveLayer
  | projective : ProjectiveLayer
  | affine     : ProjectiveLayer
  | euclidean  : ProjectiveLayer
deriving DecidableEq, Repr, Inhabited

/-- An Affine Plane obtained by Projective Descent.
An affine plane is determined by distinguishing an ideal line $H_\infty$ (`idealLine`).
Ordinary affine points are those not incident with $H_\infty$, and ordinary affine
lines are those distinct from $H_\infty$. -/
structure AffineDescent (Point Line : Type) [IncidenceStructure Point Line] where
  /-- The distinguished ideal line $H_\infty$. -/
  idealLine : Line

namespace AffineDescent

variable {Point Line : Type} [I : IncidenceStructure Point Line] (descent : AffineDescent Point Line)

/-- An affine point is a projective point not on the line at infinity. -/
def AffinePoint : Type :=
  { p : Point // ¬ incident p descent.idealLine }

/-- An affine line is a projective line distinct from the line at infinity. -/
def AffineLine : Type :=
  { l : Line // l ≠ descent.idealLine }

/-- An affine point is incident with an affine line if they are incident in the
ambient projective plane. -/
def affineIncident (p : AffinePoint descent) (l : AffineLine descent) : Prop :=
  incident p.val l.val

/-- Two affine lines are parallel if their ambient projective lines intersect
at an ideal point on $H_\infty$. -/
def parallel (l₁ l₂ : AffineLine descent) : Prop :=
  ∃ (p_ideal : Point),
    incident p_ideal descent.idealLine ∧
    incident p_ideal l₁.val ∧
    incident p_ideal l₂.val

end AffineDescent

end Theory.Hierarchy
