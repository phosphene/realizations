import Lean

/-!
# Verify.AxiomAudit (Tier 5 — Kernel Axiom Whitelist & Hard Computability Auditor)

Audits compiled environments for `Theory`, `Spec`, `Realizations`, `Proofs`, and `Verify.Solution`:
- Whitelists strictly `[propext, Classical.choice, Quot.sound]` (rejecting `sorryAx`,
  `Lean.ofReduceBool` / `native_decide`, and custom axioms).
- Hard-fails if ANY `noncomputable` declaration appears in sovereign `Spec` OR `Realizations`.
-/

namespace Verify.Audit

open Lean

/-- Explicitly whitelisted constructive foundation axioms (strictly `0 Classical.choice`). -/
def allowedAxioms : List Name :=
  [``propext, ``Quot.sound]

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

/-- Entrypoint auditing `Theory`, `Spec` (computable), `Realizations` (computable), `Proofs`, and `Verify.Solution`. -/
def runAudit : IO Unit := do
  initSearchPath (← findSysroot)
  let modules : Array Import := #[
    { module := `Theory, importAll := true },
    { module := `Spec, importAll := true },
    { module := `Realizations, importAll := true },
    { module := `Proofs, importAll := true },
    { module := `Verify.Solution, importAll := true }
  ]
  let env ← importModules modules {}
  auditScope env `Theory false
  auditScope env `Spec true
  auditScope env `Realizations true
  auditScope env `Proofs false
  auditScope env `Verify.Solution false

end Verify.Audit
