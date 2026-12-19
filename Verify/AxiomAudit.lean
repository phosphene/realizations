import Lean

/-!
# Verify.AxiomAudit

In-tree kernel axiom and computability auditor for `phosphene/realizations`.
Follows the Phosphene DFT architecture (`phosphene/exact` pattern):
- Audits compiled environments for `Theory`, `Realizations`, `Proofs`, and `Verify.Solution`.
- Whitelists strictly `[propext, Classical.choice, Quot.sound]`, rejecting `sorryAx`,
  `Lean.ofReduceBool` (`native_decide`), and any custom axiom.
- Hard-fails if any `noncomputable` declaration appears in `Realizations`.
-/

namespace Verify.Audit

open Lean

/-- Explicitly whitelisted standard foundation axioms. -/
def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- Audits all declarations prefixed by `prefixName` in environment `env`. -/
def auditDeclarations (env : Environment) (prefixName : Name) :
    CoreM (Nat × List (Name × Name) × List Name) := do
  let mut total := 0
  let mut forbiddenList : List (Name × Name) := []
  let mut noncompList : List Name := []
  for (declName, _) in env.constants.map₁.toList do
    if prefixName.isPrefixOf declName then
      total := total + 1
      let axs ← collectAxioms declName
      for ax in axs do
        if !allowedAxioms.contains ax then
          forbiddenList := (declName, ax) :: forbiddenList
      if Lean.isNoncomputable env declName then
        noncompList := declName :: noncompList
  return (total, forbiddenList, noncompList)

private def auditScope (env : Environment) (prefixName : Name)
    (enforceComputable : Bool) : IO Unit := do
  let ((total, forbiddenList, noncompList), _) ←
    (auditDeclarations env prefixName).toIO { fileName := "", fileMap := default } { env := env }
  if !forbiddenList.isEmpty then
    let errs := forbiddenList.map fun (d, ax) => s!"    - `{d}` depends on forbidden axiom `{ax}`"
    throw <| IO.userError
      s!"[AXIOM AUDIT FAIL] Forbidden axioms in `{prefixName}`:\n{String.intercalate "\n" errs}"
  if enforceComputable && !noncompList.isEmpty then
    let errs := noncompList.map fun d => s!"    - `{d}` is noncomputable"
    throw <| IO.userError
      s!"[COMPUTABILITY FAIL] Noncomputable declarations in `{prefixName}`:\n{String.intercalate "\n" errs}"
  IO.println s!"  ✔ Axiom Audit `{prefixName}`: {total} declarations audited (0 forbidden axioms, {noncompList.length} noncomputable)."

/-- Entrypoint auditing `Theory`, `Realizations` (strictly computable), `Proofs`, and `Verify.Solution`. -/
def runAudit : IO Unit := do
  initSearchPath (← findSysroot)
  let modules : Array Import := #[
    { module := `Theory },
    { module := `Realizations },
    { module := `Proofs },
    { module := `Verify.Solution }
  ]
  let env ← importModules modules {}
  auditScope env `Theory false
  auditScope env `Realizations true
  auditScope env `Proofs false
  auditScope env `Verify.Solution false

end Verify.Audit
