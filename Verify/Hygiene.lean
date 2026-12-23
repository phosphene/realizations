import Lean

/-!
# Verify.Hygiene (Tier 1 — UTF-8, Control Chars, Anti-Monolith Guardrail & Orphan Audit)

Audits every `.lean` file across the repository:
1. Valid UTF-8 encoding and zero stray control characters.
2. Generous anti-monolith guardrail (`<= 350` lines) across core libraries (`Theory/`,
   `Spec/`, `Realizations/`, `Proofs/`)—a refactor signal rather than a tight line-shaving
   cap, preserving vertical breathing room for small, flat lemmas (`docs/STANDARDS.md`).
3. **Orphan-Module Audit:** Verifies every `.lean` file on disk under each core library
   is reachable from its root barrel (`Theory.lean`, `Spec.lean`, `Realizations.lean`,
   `Proofs.lean`), preventing silent bypass of `ModuleGraph`, `Lint`, or `AxiomAudit`.
-/

namespace Verify.Hygiene

open Lean

/-- Generous anti-monolith guardrail for core libraries (refactor signal, not a tight cap). -/
def maxModuleLines : Nat := 350

private def checkFileEncoding (path : System.FilePath) (enforceLineCap : Bool) : IO Nat := do
  let bytes ← IO.FS.readBinFile path
  match String.fromUTF8? bytes with
  | none =>
    throw <| IO.userError s!"[HYGIENE FAIL] Invalid UTF-8 sequence in {path}"
  | some text =>
    for c in text.toList do
      let val := c.val.toNat
      if val < 32 && val != 10 && val != 13 && val != 9 then
        throw <| IO.userError
          s!"[HYGIENE FAIL] Stray control character (0x{Nat.toDigits 16 val}) in {path}"
    let lineCount := (text.splitOn "\n").length - (if text.endsWith "\n" then 1 else 0)
    if enforceLineCap && lineCount > maxModuleLines then
      throw <| IO.userError
        s!"[HYGIENE FAIL] {path} has {lineCount} lines (exceeds anti-monolith guardrail of {maxModuleLines})"
    return lineCount

private def pathToModuleName (path : System.FilePath) : Name :=
  let s := path.toString
  let noExt := if s.endsWith ".lean" then (s.dropEnd 5).toString else s
  let noDot := if noExt.startsWith "./" then (noExt.drop 2).toString else noExt
  (noDot.splitOn "/").foldl (fun acc seg => Name.str acc seg) Name.anonymous

private def auditSourceTree (root : System.FilePath) (enforceLineCap : Bool) : IO (List Name) := do
  let mut mods : List Name := []
  let mut maxSeen : Nat := 0
  for entry in (← root.walkDir) do
    if entry.extension == some "lean" then
      let lines ← checkFileEncoding entry enforceLineCap
      maxSeen := Nat.max maxSeen lines
      mods := pathToModuleName entry :: mods
  let capMsg :=
    if enforceLineCap then s!", all <= {maxModuleLines} lines (max {maxSeen})"
    else ""
  IO.println s!"  ✔ Hygiene `{root}`: audited {mods.length} files (valid UTF-8, zero control chars{capMsg})."
  return mods

private def auditNoOrphans (rootMod : Name) (diskMods : List Name) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := rootMod, importAll := true }] {}
  let imported := env.allImportedModuleNames
  let mut orphans : List Name := []
  for m in diskMods do
    if !imported.contains m then
      orphans := m :: orphans
  if !orphans.isEmpty then
    let errs := orphans.map fun m => s!"    - orphan module `{m}` not imported by `{rootMod}.lean`"
    throw <| IO.userError s!"[ORPHAN MODULE FAIL] `{rootMod}`:\n{String.intercalate "\n" errs}"
  IO.println s!"  ✔ Barrel Completeness `{rootMod}`: all {diskMods.length} files on disk reachable from `{rootMod}.lean`."

/-- Runs source hygiene, anti-monolith guardrail, and barrel completeness audits. -/
def runAudit : IO Unit := do
  for rootFile in #["Theory.lean", "Spec.lean", "Realizations.lean", "Proofs.lean",
                    "UnitTests.lean", "Verify.lean", "TestDriver.lean"] do
    let _ ← checkFileEncoding rootFile false
  let theoryMods ← auditSourceTree "Theory" true
  let specMods ← auditSourceTree "Spec" true
  let realMods ← auditSourceTree "Realizations" true
  let proofMods ← auditSourceTree "Proofs" true
  let _ ← auditSourceTree "UnitTests" false
  let _ ← auditSourceTree "Verify" false
  auditNoOrphans `Theory theoryMods
  auditNoOrphans `Spec specMods
  auditNoOrphans `Realizations realMods
  auditNoOrphans `Proofs proofMods

end Verify.Hygiene
