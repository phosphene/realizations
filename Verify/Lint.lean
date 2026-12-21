import Theory
import Spec
import Realizations
import Proofs
import Batteries.Tactic.Lint

/-!
# Verify.Lint (Tier 1 — Static Batteries Linters)

Runs silent Batteries linters across all four pure-`Init` core libraries
(`Theory`, `Spec`, `Realizations`, `Proofs`). Fails compilation under `warningAsError = true`.
Includes `unusedArguments` (verified clean across all four core libraries including derived
`DecidableEq`/`Repr` instances in `Spec` and `Realizations`; `dupNamespace` is not present
in Batteries `v4.36.0`).
-/

#lint- only impossibleInstance nonClassInstance simpNF simpComm checkType synTaut unusedHavesSuffices unusedArguments in Theory
#lint- only impossibleInstance nonClassInstance simpNF simpComm checkType synTaut unusedHavesSuffices unusedArguments in Spec
#lint- only impossibleInstance nonClassInstance simpNF simpComm checkType synTaut unusedHavesSuffices unusedArguments in Realizations
#lint- only impossibleInstance nonClassInstance simpNF simpComm checkType synTaut unusedHavesSuffices unusedArguments in Proofs
