module

public import Theory.Incidence

@[expose] public section

/-!
# Theory.Pappus (Layer 1a — Open-World Pappus Hexagon Configuration Axiom)

Coordinate-free synthetic formulation of Pappus's Hexagon Theorem in pure Lean 4 `Init`
(Semple & Kneebone §2.3). Algebraically equivalent to commutativity of the coordinatizing
division ring; kept strictly open-world outside `IsProjectivePlane`.
-/

namespace Theory.Pappus

open Theory.Incidence

/-- Valid Pappus configuration: two distinct carrier lines `l ≠ m`, three distinct points
    `a₁, a₂, a₃` on `l \ m`, and three distinct points `b₁, b₂, b₃` on `m \ l`. -/
def IsPappusConfig (I : IncidenceStructure) (l m : I.Line)
    (a₁ a₂ a₃ b₁ b₂ b₃ : I.Point) : Prop :=
  l ≠ m ∧
  a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
  b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧
  I.incident a₁ l ∧ I.incident a₂ l ∧ I.incident a₃ l ∧
  ¬ I.incident a₁ m ∧ ¬ I.incident a₂ m ∧ ¬ I.incident a₃ m ∧
  I.incident b₁ m ∧ I.incident b₂ m ∧ I.incident b₃ m ∧
  ¬ I.incident b₁ l ∧ ¬ I.incident b₂ l ∧ ¬ I.incident b₃ l

/-- Relational characterization of the three Pappus cross-intersections:
    `p = a₁b₂ ∩ a₂b₁`, `q = a₁b₃ ∩ a₃b₁`, `r = a₂b₃ ∩ a₃b₂`. -/
def IsPappusCrossTriple (I : IncidenceStructure) (a₁ a₂ a₃ b₁ b₂ b₃ p q r : I.Point) : Prop :=
  (∃ u v : I.Line, u ≠ v ∧ I.incident a₁ u ∧ I.incident b₂ u ∧
    I.incident a₂ v ∧ I.incident b₁ v ∧ I.incident p u ∧ I.incident p v) ∧
  (∃ u v : I.Line, u ≠ v ∧ I.incident a₁ u ∧ I.incident b₃ u ∧
    I.incident a₃ v ∧ I.incident b₁ v ∧ I.incident q u ∧ I.incident q v) ∧
  (∃ u v : I.Line, u ≠ v ∧ I.incident a₂ u ∧ I.incident b₃ u ∧
    I.incident a₃ v ∧ I.incident b₂ v ∧ I.incident r u ∧ I.incident r v)

/-- **Pappus's Axiom (Open-World Configuration Predicate):**
    In every valid Pappus hexagon configuration, the three cross-intersections are collinear. -/
def PappusAxiom (I : IncidenceStructure) : Prop :=
  ∀ (l m : I.Line) (a₁ a₂ a₃ b₁ b₂ b₃ p q r : I.Point),
    IsPappusConfig I l m a₁ a₂ a₃ b₁ b₂ b₃ →
    IsPappusCrossTriple I a₁ a₂ a₃ b₁ b₂ b₃ p q r →
    I.collinear p q r

end Theory.Pappus
