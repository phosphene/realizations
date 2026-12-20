import Theory.Incidence

/-!
# Theory.Configurations (Layer 1a — Open-World Configuration Axioms)

Additive synthetic configuration predicates in pure Lean 4 `Init` (zero coordinates).
Per `ADR-003`, configuration axioms such as Fano's axiom are NEVER baked into the base
`ProjectivePlane` typeclass so that `Mod(ProjectivePlane)` remains open-world and admits
both characteristic-2 (`P²(F2)`) and odd-characteristic (`P²(F3)`, `P²(F5)`) models.
-/

namespace Theory.Configurations

open Theory.Incidence

/-- Four points form a complete quadrangle iff they are pairwise distinct with no three collinear. -/
def IsCompleteQuadrangle {Point Line : Type} [I : IncidenceStructure Point Line]
    (a b c d : Point) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  ¬ @collinear Point Line I a b c ∧ ¬ @collinear Point Line I a b d ∧
  ¬ @collinear Point Line I a c d ∧ ¬ @collinear Point Line I b c d

/-- Relational characterization of the three diagonal points `(p, q, r)` of quadrangle `(a, b, c, d)`:
    `p = ab ∩ cd`, `q = ac ∩ bd`, `r = ad ∩ bc`, formulated constructively without `Classical.choose`. -/
def IsDiagonalTriple {Point Line : Type} [IncidenceStructure Point Line]
    (a b c d p q r : Point) : Prop :=
  (∃ ab cd : Line, ab ≠ cd ∧
    incident a ab ∧ incident b ab ∧ incident c cd ∧ incident d cd ∧
    incident p ab ∧ incident p cd) ∧
  (∃ ac bd : Line, ac ≠ bd ∧
    incident a ac ∧ incident c ac ∧ incident b bd ∧ incident d bd ∧
    incident q ac ∧ incident q bd) ∧
  (∃ ad bc : Line, ad ≠ bc ∧
    incident a ad ∧ incident d ad ∧ incident b bc ∧ incident c bc ∧
    incident r ad ∧ incident r bc)

/-- **Fano's Axiom (Open-World Configuration Predicate):**
    The three diagonal points of every complete quadrangle are non-collinear.
    Refuted in `P²(F2)` (`CHAR-001`) and satisfied universally in `P²(F3)` (`CHAR-002`). -/
def FanoAxiom (Point Line : Type) [I : IncidenceStructure Point Line] : Prop :=
  ∀ a b c d p q r : Point,
    @IsCompleteQuadrangle Point Line I a b c d →
    @IsDiagonalTriple Point Line I a b c d p q r →
    ¬ @collinear Point Line I p q r

end Theory.Configurations
