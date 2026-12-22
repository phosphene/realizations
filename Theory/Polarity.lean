module

public import Theory.Incidence

@[expose] public section

/-!
# Theory.Polarity (Layer 1a — Synthetic Collineations, Correlations, Polarities & Von Staudt Conics)

Coordinate-free synthetic formulation of projective transformations and von Staudt conics
in pure Lean 4 `Init` (Semple & Kneebone Chapter IV):
- `Collineation I J`: incidence isomorphism between bundled `IncidenceStructure`s.
- `Correlation I := Collineation I I.dual`: point-to-line incidence isomorphism.
- `Polarity I`: involutive correlation satisfying La Hire's reciprocity law.
- **Von Staudt Conic:** the locus of absolute (self-conjugate) points `I.incident p (π.polar p)`,
  synthetic tangent lines `IsTangentLine`, and non-degenerate oval conics `IsOvalConic`.
-/

namespace Theory.Polarity

open Theory.Incidence

/-- An incidence isomorphism (collineation) between two bundled `IncidenceStructure`s. -/
structure Collineation (I J : IncidenceStructure) where
  toPoint : I.Point → J.Point
  invPoint : J.Point → I.Point
  toLine : I.Line → J.Line
  invLine : J.Line → I.Line
  left_inv_point : ∀ p : I.Point, invPoint (toPoint p) = p
  right_inv_point : ∀ p : J.Point, toPoint (invPoint p) = p
  left_inv_line : ∀ l : I.Line, invLine (toLine l) = l
  right_inv_line : ∀ l : J.Line, toLine (invLine l) = l
  map_incident_iff : ∀ (p : I.Point) (l : I.Line),
    J.incident (toPoint p) (toLine l) ↔ I.incident p l

namespace Collineation

/-- Identity collineation on `I`. -/
def id (I : IncidenceStructure) : Collineation I I where
  toPoint := fun p => p
  invPoint := fun p => p
  toLine := fun l => l
  invLine := fun l => l
  left_inv_point := fun _ => rfl
  right_inv_point := fun _ => rfl
  left_inv_line := fun _ => rfl
  right_inv_line := fun _ => rfl
  map_incident_iff := fun _ _ => Iff.rfl

/-- Inverse collineation `J ≃ I`. -/
def symm {I J : IncidenceStructure} (f : Collineation I J) : Collineation J I where
  toPoint := f.invPoint
  invPoint := f.toPoint
  toLine := f.invLine
  invLine := f.toLine
  left_inv_point := f.right_inv_point
  right_inv_point := f.left_inv_point
  left_inv_line := f.right_inv_line
  right_inv_line := f.left_inv_line
  map_incident_iff := fun p l => by
    have h := f.map_incident_iff (f.invPoint p) (f.invLine l)
    rw [f.right_inv_point p, f.right_inv_line l] at h
    exact h.symm

/-- Composition of collineations `I ≃ J` and `J ≃ K`. -/
def comp {I J K : IncidenceStructure} (g : Collineation J K) (f : Collineation I J) :
    Collineation I K where
  toPoint := fun p => g.toPoint (f.toPoint p)
  invPoint := fun p => f.invPoint (g.invPoint p)
  toLine := fun l => g.toLine (f.toLine l)
  invLine := fun l => f.invLine (g.invLine l)
  left_inv_point := fun p => by rw [g.left_inv_point, f.left_inv_point]
  right_inv_point := fun p => by rw [f.right_inv_point, g.right_inv_point]
  left_inv_line := fun l => by rw [g.left_inv_line, f.left_inv_line]
  right_inv_line := fun l => by rw [f.right_inv_line, g.right_inv_line]
  map_incident_iff := fun p l =>
    (g.map_incident_iff (f.toPoint p) (f.toLine l)).trans (f.map_incident_iff p l)

end Collineation

/-- A correlation is a collineation from `I` to its syntactic dual `I.dual`. -/
abbrev Correlation (I : IncidenceStructure) : Type :=
  Collineation I I.dual

/-- A synthetic polarity on `I`: an involutive correlation exchanging points (`pole`) and
    lines (`polar`) subject to La Hire's reciprocity law. -/
structure Polarity (I : IncidenceStructure) where
  polar : I.Point → I.Line
  pole : I.Line → I.Point
  pole_polar : ∀ p : I.Point, pole (polar p) = p
  polar_pole : ∀ l : I.Line, polar (pole l) = l
  reciprocity : ∀ p q : I.Point, I.incident p (polar q) ↔ I.incident q (polar p)

namespace Polarity

variable {I : IncidenceStructure} (π : Polarity I)

/-- Every `Polarity I` induces a canonical `Correlation I` (`Collineation I I.dual`). -/
def toCorrelation : Correlation I where
  toPoint := π.polar
  invPoint := π.pole
  toLine := π.pole
  invLine := π.polar
  left_inv_point := π.pole_polar
  right_inv_point := π.polar_pole
  left_inv_line := π.polar_pole
  right_inv_line := π.pole_polar
  map_incident_iff := fun p l =>
    (π.reciprocity (π.pole l) p).trans (by rw [π.polar_pole l])

/-- Two points are conjugate under `π` iff `p` lies on the polar of `q`. -/
def conjugatePoints (p q : I.Point) : Prop :=
  I.incident p (π.polar q)

/-- Two lines are conjugate under `π` iff the pole of `l` lies on `m`. -/
def conjugateLines (l m : I.Line) : Prop :=
  I.incident (π.pole l) m

/-- A point is absolute (self-conjugate, i.e., on the von Staudt conic) iff `p ∈ polar p`. -/
def isAbsolutePoint (p : I.Point) : Prop :=
  I.incident p (π.polar p)

/-- A line is absolute (self-conjugate) iff its pole lies on it. -/
def isAbsoluteLine (l : I.Line) : Prop :=
  I.incident (π.pole l) l

/-- Synthetic tangent line to the von Staudt conic: passes through an absolute point `p`
    and meets no other absolute point `q ≠ p` (formulated constructively). -/
def IsTangentLine (l : I.Line) : Prop :=
  ∃ p : I.Point, π.isAbsolutePoint p ∧ I.incident p l ∧
    ∀ q : I.Point, π.isAbsolutePoint q → q ≠ p → ¬ I.incident q l

/-- Open-world oval condition for a von Staudt conic: no three pairwise distinct absolute
    points are collinear (holds in `char ≠ 2`; fails for diagonal polarities in `char = 2`). -/
def IsOvalConic : Prop :=
  ∀ a b c : I.Point,
    a ≠ b → a ≠ c → b ≠ c →
    π.isAbsolutePoint a → π.isAbsolutePoint b → π.isAbsolutePoint c →
    ¬ I.collinear a b c

end Polarity

end Theory.Polarity
