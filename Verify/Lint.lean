import Theory
import Realizations
import Proofs
import Batteries.Tactic.Lint

/-!
# Verify.Lint (Tier 1 — Static Batteries Linters)

Runs silent Batteries linters across the pure-`Init` core modules (`Theory`, `Realizations`, `Proofs`).
Fails compilation under `warningAsError = true` if any lint violation is detected.
-/

#lint- only impossibleInstance nonClassInstance simpNF simpComm checkType synTaut unusedHavesSuffices in Theory
#lint- only impossibleInstance nonClassInstance simpNF simpComm checkType synTaut unusedHavesSuffices in Realizations
#lint- only impossibleInstance nonClassInstance simpNF simpComm checkType synTaut unusedHavesSuffices in Proofs
