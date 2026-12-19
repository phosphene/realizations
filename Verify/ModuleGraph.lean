import Lean

/-!
# Verify.ModuleGraph

Kernel-enforced import DAG and dependency purity auditor for `phosphene/realizations`.
Modeled on `phosphene/exact` (`Tests/Audit/ModuleGraph.lean`):
- Core Dependency Purity: `Theory`, `Realizations`, `Proofs` must have zero transitive
  imports from `Batteries`, `Plausible`, `Aesop`, or `Mathlib`.
- Layer 1 Disjointness: `Theory` never imports `Realizations`, `Proofs`, `UnitTests`, `Verify`;
  `Realizations` never imports `Theory`, `Proofs`, `UnitTests`, `Verify`.
- Layer 3 Isolation: `Proofs` never imports `UnitTests` or `Verify`.
-/

namespace Verify.ModuleGraph

open Lean

private def hasAnyPrefix (modName : Name) (prefixes : List Name) : Bool :=
  prefixes.any fun p => p.isPrefixOf modName

private def checkForbiddenImports (label : String) (roots : Array Name)
    (forbiddenPrefixes : List Name) : IO Unit := do
  initSearchPath (← findSysroot)
  let imports := roots.map fun m => { module := m : Import }
  let env ← importModules imports {}
  let mut violations : List Name := []
  for modName in env.allImportedModuleNames do
    if hasAnyPrefix modName forbiddenPrefixes then
      violations := modName :: violations
  if !violations.isEmpty then
    let errs := violations.map fun m => s!"    - forbidden import `{m}`"
    throw <| IO.userError s!"[MODULE GRAPH FAIL] {label}:\n{String.intercalate "\n" errs}"
  IO.println s!"  ✔ ModuleGraph ({label}): audited {env.allImportedModuleNames.size} transitive imports."

/-- Enforces all architectural layer boundaries and pure-`Init` core dependency isolation. -/
def runAudit : IO Unit := do
  let externalDeps : List Name := [`Batteries, `Plausible, `Aesop, `Mathlib]
  checkForbiddenImports "Theory Layer 1a Purity" #[`Theory]
    ([`Realizations, `Proofs, `UnitTests, `Verify] ++ externalDeps)
  checkForbiddenImports "Realizations Layer 1b Purity" #[`Realizations]
    ([`Theory, `Proofs, `UnitTests, `Verify] ++ externalDeps)
  checkForbiddenImports "Proofs Layer 3 Purity" #[`Proofs]
    ([`UnitTests, `Verify] ++ externalDeps)

end Verify.ModuleGraph
