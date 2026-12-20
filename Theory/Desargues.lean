import Theory.Incidence

/-!
# Theory.Desargues (Layer 1a — Open-World Desargues Configuration Axiom)

Coordinate-free synthetic formulation of Desargues's Theorem in pure Lean 4 `Init`
(Semple & Kneebone §2.2). Kept strictly additive/open-world (never added to base
`ProjectivePlane`) so non-Desarguesian incidence planes remain admissible models.
-/

namespace Theory.Desargues

open Theory.Incidence

/-- Three points form a non-degenerate triangle iff they are pairwise distinct and not collinear. -/
def IsTriangle {Point Line : Type} [I : IncidenceStructure Point Line]
    (a b c : Point) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ @collinear Point Line I a b c

/-- Two triangles `(a₁, b₁, c₁)` and `(a₂, b₂, c₂)` are perspective from point `o` iff
    corresponding vertices are distinct and lie on three distinct lines concurrent at `o`. -/
def IsPerspectiveFromPoint {Point Line : Type} [I : IncidenceStructure Point Line]
    (a₁ b₁ c₁ a₂ b₂ c₂ o : Point) : Prop :=
  @IsTriangle Point Line I a₁ b₁ c₁ ∧ @IsTriangle Point Line I a₂ b₂ c₂ ∧
  a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ c₁ ≠ c₂ ∧
  ∃ (la lb lc : Line), la ≠ lb ∧ la ≠ lc ∧ lb ≠ lc ∧
    incident o la ∧ incident a₁ la ∧ incident a₂ la ∧
    incident o lb ∧ incident b₁ lb ∧ incident b₂ lb ∧
    incident o lc ∧ incident c₁ lc ∧ incident c₂ lc

/-- Corresponding side-intersections `(p, q, r)` of two triangles lie on a common axis line. -/
def IsPerspectiveFromLine {Point Line : Type} [I : IncidenceStructure Point Line]
    (a₁ b₁ c₁ a₂ b₂ c₂ : Point) : Prop :=
  ∃ (p q r : Point),
    (∃ l₁ l₂ : Line, l₁ ≠ l₂ ∧ incident a₁ l₁ ∧ incident b₁ l₁ ∧
      incident a₂ l₂ ∧ incident b₂ l₂ ∧ incident p l₁ ∧ incident p l₂) ∧
    (∃ l₁ l₂ : Line, l₁ ≠ l₂ ∧ incident b₁ l₁ ∧ incident c₁ l₁ ∧
      incident b₂ l₂ ∧ incident c₂ l₂ ∧ incident q l₁ ∧ incident q l₂) ∧
    (∃ l₁ l₂ : Line, l₁ ≠ l₂ ∧ incident c₁ l₁ ∧ incident a₁ l₁ ∧
      incident c₂ l₂ ∧ incident a₂ l₂ ∧ incident r l₁ ∧ incident r l₂) ∧
    @collinear Point Line I p q r

/-- **Desargues's Axiom (Open-World Configuration Predicate):**
    Every pair of triangles perspective from a point is perspective from a line. -/
def DesarguesAxiom (Point Line : Type) [I : IncidenceStructure Point Line] : Prop :=
  ∀ a₁ b₁ c₁ a₂ b₂ c₂ o : Point,
    @IsPerspectiveFromPoint Point Line I a₁ b₁ c₁ a₂ b₂ c₂ o →
    @IsPerspectiveFromLine Point Line I a₁ b₁ c₁ a₂ b₂ c₂

/-- **Dual (Converse) of Desargues:** Two trilateral triangles `(l₁, m₁, n₁)` and `(l₂, m₂, n₂)`
    perspective from a line are perspective from a point—exactly `DesarguesAxiom` on the dual plane. -/
def DualDesarguesAxiom (Point Line : Type) [I : IncidenceStructure Point Line] : Prop :=
  @DesarguesAxiom Line Point ⟨fun l p => I.incident p l⟩

end Theory.Desargues
