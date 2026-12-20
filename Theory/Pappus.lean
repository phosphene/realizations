import Theory.Incidence

/-!
# Theory.Pappus (Layer 1a — Open-World Pappus Hexagon Configuration Axiom)

Coordinate-free synthetic formulation of Pappus's Hexagon Theorem in pure Lean 4 `Init`
(Semple & Kneebone §2.3). Algebraically equivalent to commutativity of the coordinatizing
division ring; kept strictly open-world outside `ProjectivePlane`.
-/

namespace Theory.Pappus

open Theory.Incidence

/-- Valid Pappus configuration: two distinct carrier lines `l ≠ m`, three distinct points
    `a₁, a₂, a₃` on `l \ m`, and three distinct points `b₁, b₂, b₃` on `m \ l`. -/
def IsPappusConfig {Point Line : Type} [IncidenceStructure Point Line]
    (l m : Line) (a₁ a₂ a₃ b₁ b₂ b₃ : Point) : Prop :=
  l ≠ m ∧
  a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
  b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧
  incident a₁ l ∧ incident a₂ l ∧ incident a₃ l ∧
  ¬ incident a₁ m ∧ ¬ incident a₂ m ∧ ¬ incident a₃ m ∧
  incident b₁ m ∧ incident b₂ m ∧ incident b₃ m ∧
  ¬ incident b₁ l ∧ ¬ incident b₂ l ∧ ¬ incident b₃ l

/-- Relational characterization of the three Pappus cross-intersections:
    `p = a₁b₂ ∩ a₂b₁`, `q = a₁b₃ ∩ a₃b₁`, `r = a₂b₃ ∩ a₃b₂`. -/
def IsPappusCrossTriple {Point Line : Type} [IncidenceStructure Point Line]
    (a₁ a₂ a₃ b₁ b₂ b₃ p q r : Point) : Prop :=
  (∃ u v : Line, u ≠ v ∧ incident a₁ u ∧ incident b₂ u ∧
    incident a₂ v ∧ incident b₁ v ∧ incident p u ∧ incident p v) ∧
  (∃ u v : Line, u ≠ v ∧ incident a₁ u ∧ incident b₃ u ∧
    incident a₃ v ∧ incident b₁ v ∧ incident q u ∧ incident q v) ∧
  (∃ u v : Line, u ≠ v ∧ incident a₂ u ∧ incident b₃ u ∧
    incident a₃ v ∧ incident b₂ v ∧ incident r u ∧ incident r v)

/-- **Pappus's Axiom (Open-World Configuration Predicate):**
    In every valid Pappus hexagon configuration, the three cross-intersections are collinear. -/
def PappusAxiom (Point Line : Type) [I : IncidenceStructure Point Line] : Prop :=
  ∀ (l m : Line) (a₁ a₂ a₃ b₁ b₂ b₃ p q r : Point),
    @IsPappusConfig Point Line I l m a₁ a₂ a₃ b₁ b₂ b₃ →
    @IsPappusCrossTriple Point Line I a₁ a₂ a₃ b₁ b₂ b₃ p q r →
    @collinear Point Line I p q r

end Theory.Pappus
