module

public import Spec.Incidence

@[expose] public section

/-!
# Spec.Hierarchy (Layer 1b — Sovereign Executable Affine Descent Spec)

Coordinate-free executable reference semantics for projective-to-affine descent
by distinguishing a line at infinity `H_∞` (`idealLine`), in pure Lean 4 `Init`.
-/

namespace Spec

/-- Coordinate-free finite affine descent determined by a distinguished line at infinity `H_∞`. -/
structure FiniteAffineDescent (P L : Type) where
  /-- Ambient finite projective/incidence plane. -/
  plane     : FiniteIncidence P L
  /-- Distinguished ideal line `H_∞`. -/
  idealLine : L

namespace FiniteAffineDescent

/-- True iff `p` lies on the distinguished line at infinity `H_∞`. -/
def isIdealPoint {P L : Type} (D : FiniteAffineDescent P L) (p : P) : Bool :=
  D.plane.inc p D.idealLine

/-- Ordinary affine points (points not incident with `H_∞`). -/
def affinePoints {P L : Type} (D : FiniteAffineDescent P L) : List P :=
  D.plane.pts.filter fun p => !D.isIdealPoint p

/-- Ideal points on the line at infinity `H_∞`. -/
def idealPoints {P L : Type} (D : FiniteAffineDescent P L) : List P :=
  D.plane.pts.filter D.isIdealPoint

/-- Ordinary affine lines (lines distinct from `H_∞`). -/
def affineLines {P L : Type} [DecidableEq L] (D : FiniteAffineDescent P L) : List L :=
  D.plane.lns.filter fun l => l != D.idealLine

/-- Reference projective parallelism: `l₁` and `l₂` share an ideal point on `H_∞`. -/
def parallel {P L : Type} (D : FiniteAffineDescent P L) (l₁ l₂ : L) : Bool :=
  D.plane.pts.any fun p =>
    D.plane.inc p D.idealLine && D.plane.inc p l₁ && D.plane.inc p l₂

/-- All affine lines parallel to `l`. -/
def parallelClass {P L : Type} [DecidableEq L] (D : FiniteAffineDescent P L) (l : L) : List L :=
  D.affineLines.filter fun m => D.parallel l m

end FiniteAffineDescent

end Spec
