module

public import Theory.Configurations
public import Realizations.FiniteFields.F2
public import Realizations.FiniteFields.F3
public import Realizations.FiniteFields.F5
public import Proofs.Canonical
import Proofs.Algebra.FiniteFields
import Proofs.Projective.FanoCharTwo
import Proofs.Projective.FanoChar

public section

/-!
# Proofs.Characteristics (Layer 3 — Two-Sided Syntactic Independence of Fano's Axiom)

Specializes `fano_iff_characteristic_ne_two` (zero `Classical.choice`) to establish
two-sided syntactic independence of Fano's axiom:
1. **`CHAR-001` (`fano_axiom_false_f2`):** `¬ FanoAxiom (homogeneousIncidence F2)`
2. **`CHAR-002` (`fano_axiom_true_f3`):** `FanoAxiom (homogeneousIncidence F3)`
3. **`fano_axiom_true_f5`:** `FanoAxiom (homogeneousIncidence F5)`
-/

namespace Proofs.Characteristics

open Realizations
open Theory.Configurations
open Proofs.Canonical
open Proofs.Algebra.FiniteFields
open Proofs.Projective

/-- **Ledger Promotion Theorem (`CHAR-001`):**
    Fano's Axiom fails in the Fano plane ℙ²(𝔽₂) (characteristic 2). -/
theorem fano_axiom_false_f2 : ¬ FanoAxiom (homogeneousIncidence F2) :=
  not_fano_of_characteristic_two two_eq_zero_f2

/-- **Ledger Promotion Theorem (`CHAR-002`):**
    Fano's Axiom holds universally across every complete quadrangle in ℙ²(𝔽₃) (characteristic 3). -/
theorem fano_axiom_true_f3 : FanoAxiom (homogeneousIncidence F3) :=
  fano_of_characteristic_ne_two two_ne_zero_f3

/-- Fano's Axiom holds universally across every complete quadrangle in ℙ²(𝔽₅) (characteristic 5). -/
theorem fano_axiom_true_f5 : FanoAxiom (homogeneousIncidence F5) :=
  fano_of_characteristic_ne_two two_ne_zero_f5

/-- **Complete Two-Sided Syntactic Independence of Fano's Axiom:**
    `ℙ²(𝔽₂) ⊨ Σ_Proj ∧ ¬φ_Fano` and `ℙ²(𝔽₃) ⊨ Σ_Proj ∧ φ_Fano`. -/
theorem fano_independent :
    ¬ FanoAxiom (homogeneousIncidence F2) ∧ FanoAxiom (homogeneousIncidence F3) :=
  ⟨fano_axiom_false_f2, fano_axiom_true_f3⟩

end Proofs.Characteristics
