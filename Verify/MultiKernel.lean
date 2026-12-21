import Lean
import Verify.Solution

/-!
# Verify.MultiKernel (`lake exe RealizationsMultiKernel` — Native 6-Kernel Independent Replay)

Replaces brittle shell scripts with a typechecked Lean 4 executable that:
1. Dynamically discovers every public theorem under `Verify.Solution.*` directly from
   the compiled Lean environment (`importAll := true`) — zero hardcoded contract lists.
2. Exports their exact transitive closure via `lake env leanexport`.
3. Replays the NDJSON export across all 6 kernels bundled with Lean v4.36.0 via
   `lake check --from-export=... --paranoid` (supporting `--no-sandbox` for macOS).
4. Runs direct `.olean` replay via `lake env leanchecker -v Verify.Solution`.
-/

namespace Verify.MultiKernel

open Lean

private def discoverSolutionTheorems : IO (Array String) := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Verify.Solution, importAll := true }] {}
  let mut names : Array String := #[]
  for (declName, info) in env.constants.map₁.toList do
    if (`Verify.Solution).isPrefixOf declName && !declName.isInternal then
      if info matches .thmInfo _ then
        names := names.push declName.toString
  let sorted := names.qsort (· < ·)
  if sorted.isEmpty then
    throw <| IO.userError "[MULTIKERNEL FAIL] Discovered zero theorems under `Verify.Solution`."
  return sorted

private def runStep (label : String) (cmd : String) (args : Array String) : IO Unit := do
  let child ← IO.Process.spawn {
    cmd := cmd
    args := args
    stdin := .inherit
    stdout := .inherit
    stderr := .inherit
  }
  let code ← child.wait
  if code != 0 then
    throw <| IO.userError s!"[MULTIKERNEL FAIL] {label} exited with code {code}."

/-- Entrypoint for `lake exe RealizationsMultiKernel [--no-sandbox]`. -/
def run (args : List String) : IO Unit := do
  let noSandbox := args.contains "--no-sandbox"
  for arg in args do
    if arg != "--no-sandbox" then
      throw <| IO.userError s!"Unknown option `{arg}`. Usage: lake exe RealizationsMultiKernel [--no-sandbox]"
  let decls ← discoverSolutionTheorems
  IO.println s!"=== Exporting transitive closure of {decls.size} discovered contracts in Verify.Solution ==="
  let pid ← IO.Process.getPID
  let exportPath : System.FilePath := s!"/tmp/realizations-solution-{pid}.ndjson"
  try
    let out ← IO.Process.output {
      cmd := "lake"
      args := #["env", "leanexport", "Verify.Solution", "--"] ++ decls
    }
    if out.exitCode != 0 then
      throw <| IO.userError s!"[MULTIKERNEL FAIL] leanexport failed ({out.exitCode}):\n{out.stderr}"
    IO.FS.writeFile exportPath out.stdout
    let lineCount := (out.stdout.splitOn "\n").length - (if out.stdout.endsWith "\n" then 1 else 0)
    IO.println s!"Exported {lineCount} NDJSON lines ({out.stdout.utf8ByteSize} bytes)."
    IO.println "=== Replaying NDJSON export across all 6 bundled independent kernels ==="
    let checkArgs : Array String :=
      if noSandbox then
        #["check", s!"--from-export={exportPath}", "--paranoid", "--inadvisably-no-sandbox"]
      else
        #["check", s!"--from-export={exportPath}", "--paranoid"]
    runStep "lake check --paranoid" "lake" checkArgs
    IO.println "=== Running direct .olean replay on Verify.Solution ==="
    runStep "leanchecker" "lake" #["env", "leanchecker", "-v", "Verify.Solution"]
    IO.println "=== ALL 6 INDEPENDENT KERNELS ACCEPTED VERIFY.SOLUTION CLEANLY ==="
  finally
    if ← exportPath.pathExists then
      IO.FS.removeFile exportPath

end Verify.MultiKernel

def main (args : List String) : IO Unit :=
  Verify.MultiKernel.run args
