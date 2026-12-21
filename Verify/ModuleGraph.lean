import Lean

/-!
# Verify.ModuleGraph (Tier 1 — Kernel Import DAG, Layer Purity & 2D Modularity Budgets)

Enforces two complementary invariants across the pure-`Init` core libraries
(`Theory`, `Spec`, `Realizations`, `Proofs`):
1. **Kernel Import Purity & Three-Way Layer 1 Disjointness** (`env.allImportedModuleNames`):
   * Zero transitive imports from `Batteries`, `Plausible`, `Aesop`, or `Mathlib`.
   * Three-way Layer 1 disjointness across `Theory`, `Spec`, and `Realizations`.
   * Layer 3 isolation (`Proofs` never imports `UnitTests` or `Verify`).
2. **2D Modularity Law** (paired with the `<= 100`-line cap in `Verify.Hygiene`):
   * **Zero Internal Barrel Imports:** No leaf core module may import a root barrel
     (`Theory`, `Spec`, `Realizations`, `Proofs`) or any subdirectory barrel
     (e.g. `Realizations.FiniteFields`, `Proofs.Algebra`, `Proofs.Projective`).
   * **Per-Library Import DAG Depth Ceilings:** Bounds longest directed core import chains
     (`Theory <= 1`, `Spec <= 1`, `Realizations <= 3`, `Proofs <= 10` total / `<= 9` intra).
-/

namespace Verify.ModuleGraph

open Lean

private def coreRoots : List String := ["Theory", "Spec", "Realizations", "Proofs"]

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

private def pathToModuleString (path : System.FilePath) : String :=
  let s := path.toString
  let noExt := if s.endsWith ".lean" then (s.dropEnd 5).toString else s
  let noDot := if noExt.startsWith "./" then (noExt.drop 2).toString else noExt
  String.intercalate "." (noDot.splitOn "/")

private def parseDirectImports (path : System.FilePath) : IO (List String) := do
  let text ← IO.FS.readFile path
  let mut imps : List String := []
  for line in text.splitOn "\n" do
    let trimmed := line.trimAscii.toString
    if trimmed.startsWith "import " then
      let rest := ((trimmed.drop 7).toString).trimAscii.toString
      match rest.splitOn " " with
      | modStr :: _ =>
        if !modStr.isEmpty then
          imps := modStr :: imps
      | [] => pure ()
  return imps.reverse

private def libOfModule (modStr : String) : String :=
  match modStr.splitOn "." with
  | h :: _ => h
  | [] => ""

private def isCoreModule (modStr : String) : Bool :=
  coreRoots.contains (libOfModule modStr)

private partial def computeDepth (graph : Std.HashMap String (List String))
    (sameLibOnly : Option String) (modStr : String) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | fuel' + 1 =>
    let imps := (graph.getD modStr []).filter fun d =>
      isCoreModule d && match sameLibOnly with
      | none => true
      | some lib => libOfModule d == lib
    imps.foldl (fun acc d => Nat.max acc (1 + computeDepth graph sameLibOnly d fuel')) 0

private def check2DModularity : IO Unit := do
  let mut barrels : Std.HashSet String := {}
  for root in coreRoots do
    barrels := barrels.insert root
  let mut leaves : List (String × List String) := []
  let mut graph : Std.HashMap String (List String) := {}
  for root in coreRoots do
    for entry in (← (System.FilePath.mk root).walkDir) do
      if entry.extension == some "lean" then
        let modStr := pathToModuleString entry
        let noExt := (entry.toString.dropEnd 5).toString
        let isSubBarrel ← (System.FilePath.mk noExt).isDir
        let imps ← parseDirectImports entry
        graph := graph.insert modStr imps
        if isSubBarrel then
          barrels := barrels.insert modStr
        else
          leaves := (modStr, imps) :: leaves

  -- Rule A: No internal barrel imports in any leaf core module
  let mut barrelViolations : List String := []
  for (modStr, imps) in leaves do
    for imp in imps do
      if barrels.contains imp then
        barrelViolations := s!"    - `{modStr}` imports barrel `{imp}`" :: barrelViolations
  if !barrelViolations.isEmpty then
    throw <| IO.userError
      s!"[2D MODULARITY FAIL] Internal barrel imports forbidden:\n{String.intercalate "\n" barrelViolations.reverse}"
  IO.println s!"  ✔ 2D Modularity (No Internal Barrels): audited {leaves.length} leaf modules against {barrels.size} barrels."

  -- Rule B: Per-library import DAG depth ceilings
  let budgets : List (String × Nat × Option Nat) :=
    [("Theory", 1, none), ("Spec", 1, none), ("Realizations", 3, none), ("Proofs", 10, some 9)]
  let fuel := graph.size + 1
  for (lib, maxTotal, maxIntraOpt) in budgets do
    let libLeaves := leaves.filter fun (m, _) => libOfModule m == lib
    let mut worstTotal : Nat := 0
    let mut worstTotalMod : String := "(none)"
    let mut worstIntra : Nat := 0
    let mut worstIntraMod : String := "(none)"
    for (m, _) in libLeaves do
      let td := computeDepth graph none m fuel
      if td > worstTotal then
        worstTotal := td
        worstTotalMod := m
      let id := computeDepth graph (some lib) m fuel
      if id > worstIntra then
        worstIntra := id
        worstIntraMod := m
    if worstTotal > maxTotal then
      throw <| IO.userError
        s!"[2D MODULARITY FAIL] `{lib}` total DAG depth {worstTotal} (`{worstTotalMod}`) exceeds ceiling {maxTotal}"
    match maxIntraOpt with
    | some maxIntra =>
      if worstIntra > maxIntra then
        throw <| IO.userError
          s!"[2D MODULARITY FAIL] `{lib}` intra-library DAG depth {worstIntra} (`{worstIntraMod}`) exceeds ceiling {maxIntra}"
      IO.println s!"  ✔ 2D Modularity (`{lib}` DAG depth): total {worstTotal}/{maxTotal} (`{worstTotalMod}`), intra {worstIntra}/{maxIntra} (`{worstIntraMod}`)."
    | none =>
      IO.println s!"  ✔ 2D Modularity (`{lib}` DAG depth): total {worstTotal}/{maxTotal} (`{worstTotalMod}`)."

/-- Enforces all architectural layer boundaries, pure-`Init` isolation, and 2D modularity budgets. -/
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
  check2DModularity

end Verify.ModuleGraph
