import Lean

/-!
# Verify.ModuleGraph (Tier 1 — Kernel Import DAG & Three-Way Layer 1 Disjointness)

Enforces via `env.allImportedModuleNames`:
- Core Dependency Purity: `Theory`, `Spec`, `Realizations`, `Proofs` have zero transitive
  imports from `Batteries`, `Plausible`, `Aesop`, or `Mathlib`.
- Three-Way Layer 1 Disjointness (AWS Cedar `Spec/` sovereignty):
  * `Theory` never imports `Spec`, `Realizations`, `Proofs`, `UnitTests`, `Verify`.
  * `Spec` never imports `Theory`, `Realizations`, `Proofs`, `UnitTests`, `Verify`.
  * `Realizations` never imports `Theory`, `Spec`, `Proofs`, `UnitTests`, `Verify`.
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
    ([`Spec, `Realizations, `Proofs, `UnitTests, `Verify] ++ externalDeps)
  checkForbiddenImports "Spec Layer 1b Purity" #[`Spec]
    ([`Theory, `Realizations, `Proofs, `UnitTests, `Verify] ++ externalDeps)
  checkForbiddenImports "Realizations Layer 1c Purity" #[`Realizations]
    ([`Theory, `Spec, `Proofs, `UnitTests, `Verify] ++ externalDeps)
  checkForbiddenImports "Proofs Layer 3 Purity" #[`Proofs]
    ([`UnitTests, `Verify] ++ externalDeps)

end Verify.ModuleGraph
