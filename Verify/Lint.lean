import Theory
import Spec
import Realizations
import Proofs
import Batteries.Tactic.Lint

/-!
# Verify.Lint (Tier 1 — Static Batteries Linters)

Runs silent Batteries linters across all four pure-`Init` core libraries
(`Theory`, `Spec`, `Realizations`, `Proofs`). Fails compilation under `warningAsError = true`.
-/

#lint- only impossibleInstance nonClassInstance simpNF simpComm checkType synTaut unusedHavesSuffices in Theory
#lint- only impossibleInstance nonClassInstance simpNF simpComm checkType synTaut unusedHavesSuffices in Spec
#lint- only impossibleInstance nonClassInstance simpNF simpComm checkType synTaut unusedHavesSuffices in Realizations
#lint- only impossibleInstance nonClassInstance simpNF simpComm checkType synTaut unusedHavesSuffices in Proofs
