module

public import Theory.Incidence

@[expose] public section

/-!
# Projective Hierarchy and Affine Descent

Following Semple & Kneebone (*Algebraic Projective Geometry*, 1952), lower geometries
(affine, Euclidean) arise from projective geometry by distinguishing invariant ideal
elements (`idealLine` $H_\infty$) without destroying the ambient projective structure.
-/

namespace Theory.Hierarchy

open Theory.Incidence

/-- The strata of the Projective Hierarchy. -/
inductive ProjectiveLayer
  | projective : ProjectiveLayer
  | affine     : ProjectiveLayer
  | euclidean  : ProjectiveLayer
deriving DecidableEq, Repr, Inhabited

/-- An Affine Plane obtained by Projective Descent from an explicit `IncidenceStructure`
    by distinguishing an ideal line at infinity $H_\infty$ (`idealLine`). -/
structure AffineDescent (I : IncidenceStructure) where
  /-- The distinguished ideal line $H_\infty$. -/
  idealLine : I.Line

namespace AffineDescent

variable {I : IncidenceStructure} (descent : AffineDescent I)

/-- An affine point is a projective point not on the line at infinity. -/
def AffinePoint : Type :=
  { p : I.Point // ¬ I.incident p descent.idealLine }

/-- An affine line is a projective line distinct from the line at infinity. -/
def AffineLine : Type :=
  { l : I.Line // l ≠ descent.idealLine }

/-- An affine point is incident with an affine line iff they are incident in `I`. -/
def affineIncident (p : AffinePoint descent) (l : AffineLine descent) : Prop :=
  I.incident p.val l.val

/-- Two affine lines are parallel iff their ambient projective lines intersect on $H_\infty$. -/
def parallel (l₁ l₂ : AffineLine descent) : Prop :=
  ∃ p_ideal : I.Point,
    I.incident p_ideal descent.idealLine ∧
    I.incident p_ideal l₁.val ∧
    I.incident p_ideal l₂.val

end AffineDescent

end Theory.Hierarchy
