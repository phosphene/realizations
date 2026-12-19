import Lean

/-!
# Verify.AxiomAudit

In-tree compile-time and CI axiom auditor for `phosphene/realizations`.
Follows the Phosphene Multi-Kernel Verification Architecture (`phosphene/exact` pattern):
- Audits compiled environments for `Realizations`, `Theory`, and `Proofs`.
- Whitelists only the standard Lean core axioms: `propext`, `Classical.choice`, `Quot.sound`.
- Strictly fails if `sorryAx` or non-standard axioms are present in any verified theorem.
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

/-- Entrypoint to audit the complete `Realizations`, `Theory`, and `Proofs` modules. -/
def runAudit : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := #[{ module := `Theory }, { module := `Realizations }, { module := `Proofs }]
  let env ← importModules modules {}
  let prefixes := [`Theory, `Realizations, `Proofs]
  for p in prefixes do
    let ((total, forbiddenList, noncompList), _) ←
      (auditDeclarations env p).toIO { fileName := "", fileMap := default } { env := env }
    if !forbiddenList.isEmpty then
      let errs := forbiddenList.map fun (d, ax) => s!"    - `{d}` depends on forbidden axiom `{ax}`"
      throw <| IO.userError s!"[AXIOM AUDIT FAILED] Forbidden axioms in `{p}`:\n{String.intercalate "\n" errs}"
    IO.println s!"  ✔ Axiom Audit `{p}`: {total} declarations audited (0 forbidden axioms, {noncompList.length} noncomputable)."

end Verify.Audit
