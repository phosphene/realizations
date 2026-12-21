module

public import Theory.Incidence

@[expose] public section

/-!
# Theory.Configurations (Layer 1a — Open-World Configuration Axioms)

Additive synthetic configuration predicates in pure Lean 4 `Init` (zero coordinates).
Kept strictly outside `IsProjectivePlane` so both characteristic-2 (`P²(F2)`) and
odd-characteristic (`P²(F3)`, `P²(F5)`) models remain admissible.
-/

namespace Theory.Configurations

open Theory.Incidence

/-- Four points form a complete quadrangle iff they are pairwise distinct with no three collinear. -/
def IsCompleteQuadrangle (I : IncidenceStructure) (a b c d : I.Point) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  ¬ I.collinear a b c ∧ ¬ I.collinear a b d ∧
  ¬ I.collinear a c d ∧ ¬ I.collinear b c d

/-- Relational characterization of the three diagonal points `(p, q, r)` of quadrangle `(a, b, c, d)`:
    `p = ab ∩ cd`, `q = ac ∩ bd`, `r = ad ∩ bc`, formulated constructively without `Classical.choose`. -/
def IsDiagonalTriple (I : IncidenceStructure) (a b c d p q r : I.Point) : Prop :=
  (∃ ab cd : I.Line, ab ≠ cd ∧
    I.incident a ab ∧ I.incident b ab ∧ I.incident c cd ∧ I.incident d cd ∧
    I.incident p ab ∧ I.incident p cd) ∧
  (∃ ac bd : I.Line, ac ≠ bd ∧
    I.incident a ac ∧ I.incident c ac ∧ I.incident b bd ∧ I.incident d bd ∧
    I.incident q ac ∧ I.incident q bd) ∧
  (∃ ad bc : I.Line, ad ≠ bc ∧
    I.incident a ad ∧ I.incident d ad ∧ I.incident b bc ∧ I.incident c bc ∧
    I.incident r ad ∧ I.incident r bc)

/-- **Fano's Axiom (Open-World Configuration Predicate):**
    The three diagonal points of every complete quadrangle are non-collinear. -/
def FanoAxiom (I : IncidenceStructure) : Prop :=
  ∀ a b c d p q r : I.Point,
    IsCompleteQuadrangle I a b c d →
    IsDiagonalTriple I a b c d p q r →
    ¬ I.collinear p q r

end Theory.Configurations
