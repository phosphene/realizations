module

public import Theory.Incidence

@[expose] public section

/-!
# Theory.Desargues (Layer 1a — Open-World Desargues Configuration Axiom)

Coordinate-free synthetic formulation of Desargues's Theorem in pure Lean 4 `Init`
(Semple & Kneebone §2.2). Kept strictly additive/open-world so non-Desarguesian
incidence planes remain admissible models.
-/

namespace Theory.Desargues

open Theory.Incidence

/-- Three points form a non-degenerate triangle iff they are pairwise distinct and not collinear. -/
def IsTriangle (I : IncidenceStructure) (a b c : I.Point) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ I.collinear a b c

/-- Two triangles `(a₁, b₁, c₁)` and `(a₂, b₂, c₂)` are perspective from point `o` iff
    corresponding vertices are distinct and lie on three distinct lines concurrent at `o`. -/
def IsPerspectiveFromPoint (I : IncidenceStructure) (a₁ b₁ c₁ a₂ b₂ c₂ o : I.Point) : Prop :=
  IsTriangle I a₁ b₁ c₁ ∧ IsTriangle I a₂ b₂ c₂ ∧
  a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ c₁ ≠ c₂ ∧
  ∃ la lb lc : I.Line, la ≠ lb ∧ la ≠ lc ∧ lb ≠ lc ∧
    I.incident o la ∧ I.incident a₁ la ∧ I.incident a₂ la ∧
    I.incident o lb ∧ I.incident b₁ lb ∧ I.incident b₂ lb ∧
    I.incident o lc ∧ I.incident c₁ lc ∧ I.incident c₂ lc

/-- Corresponding side-intersections `(p, q, r)` of two triangles lie on a common axis line. -/
def IsPerspectiveFromLine (I : IncidenceStructure) (a₁ b₁ c₁ a₂ b₂ c₂ : I.Point) : Prop :=
  ∃ p q r : I.Point,
    (∃ l₁ l₂ : I.Line, l₁ ≠ l₂ ∧ I.incident a₁ l₁ ∧ I.incident b₁ l₁ ∧
      I.incident a₂ l₂ ∧ I.incident b₂ l₂ ∧ I.incident p l₁ ∧ I.incident p l₂) ∧
    (∃ l₁ l₂ : I.Line, l₁ ≠ l₂ ∧ I.incident b₁ l₁ ∧ I.incident c₁ l₁ ∧
      I.incident b₂ l₂ ∧ I.incident c₂ l₂ ∧ I.incident q l₁ ∧ I.incident q l₂) ∧
    (∃ l₁ l₂ : I.Line, l₁ ≠ l₂ ∧ I.incident c₁ l₁ ∧ I.incident a₁ l₁ ∧
      I.incident c₂ l₂ ∧ I.incident a₂ l₂ ∧ I.incident r l₁ ∧ I.incident r l₂) ∧
    I.collinear p q r

/-- **Desargues's Axiom (Open-World Configuration Predicate):**
    Every pair of triangles perspective from a point is perspective from a line. -/
def DesarguesAxiom (I : IncidenceStructure) : Prop :=
  ∀ a₁ b₁ c₁ a₂ b₂ c₂ o : I.Point,
    IsPerspectiveFromPoint I a₁ b₁ c₁ a₂ b₂ c₂ o →
    IsPerspectiveFromLine I a₁ b₁ c₁ a₂ b₂ c₂

/-- **Dual (Converse) of Desargues:** Desargues's axiom on the dual incidence structure `I.dual`. -/
def DualDesarguesAxiom (I : IncidenceStructure) : Prop :=
  DesarguesAxiom I.dual

end Theory.Desargues
