import Lean

/-!
# Verify.LedgerAudit (Tier 5 — Kernel-Checked Lean Binding Audit for `Ledger/facts/*.md`)

Cleanly separates Markdown validation (`scripts/verify_ledger.py`) from Lean verification:
reads `bindings.unit_test` and `bindings.theorem` from `Ledger/facts/*.md` frontmatter and
resolves them directly against compiled Lean `Environment`s (`Proofs` and `UnitTests`) via
`env.find?`—zero Python regex scanning of `.lean` source files.
-/

namespace Verify.LedgerAudit

open Lean

private structure CardBindings where
  file : String
  status : String
  unitTest : Option String
  theoremName : Option String

private def stripQuotes (s : String) : String :=
  let t := s.trimAscii.toString
  if t.length >= 2 && ((t.startsWith "\"" && t.endsWith "\"") || (t.startsWith "'" && t.endsWith "'")) then
    ((t.drop 1).dropEnd 1).toString
  else
    t

private def parseName (s : String) : Name :=
  (s.splitOn ".").foldl (fun acc seg => Name.str acc seg) Name.anonymous

private def parseCardBindings (path : System.FilePath) : IO CardBindings := do
  let text ← IO.FS.readFile path
  let lines := text.splitOn "\n"
  let mut inFrontmatter := false
  let mut doneFrontmatter := false
  let mut inBindings := false
  let mut status := ""
  let mut unitTest : Option String := none
  let mut theoremName : Option String := none
  for line in lines do
    let trimmed := line.trimAscii.toString
    if !inFrontmatter && !doneFrontmatter then
      if trimmed == "---" then inFrontmatter := true
    else if inFrontmatter then
      if trimmed == "---" then
        inFrontmatter := false
        doneFrontmatter := true
      else if !line.startsWith " " && !line.startsWith "\t" then
        inBindings := trimmed == "bindings:"
        if trimmed.startsWith "status:" then
          status := stripQuotes ((trimmed.drop 7).toString)
      else if inBindings then
        if trimmed.startsWith "unit_test:" then
          let v := stripQuotes ((trimmed.drop 10).toString)
          if !v.isEmpty && v != "null" then unitTest := some v
        else if trimmed.startsWith "theorem:" then
          let v := stripQuotes ((trimmed.drop 8).toString)
          if !v.isEmpty && v != "null" then theoremName := some v
  return { file := path.toString, status, unitTest, theoremName }

/-- Kernel-resolves all `Ledger/facts/*.md` Lean bindings against compiled environments. -/
def runAudit (checkUnitTests : Bool := true) : IO Unit := do
  let factsDir : System.FilePath := "Ledger/facts"
  let mut cards : List CardBindings := []
  for entry in (← factsDir.readDir) do
    if entry.path.extension == some "md" then
      cards := (← parseCardBindings entry.path) :: cards
  if cards.isEmpty then
    throw <| IO.userError "[LEDGER AUDIT FAIL] No fact cards found in `Ledger/facts/`."

  initSearchPath (← findSysroot)
  let proofsEnv ← importModules #[{ module := `Proofs, importAll := true }] {}
  let unitEnv? : Option Environment ←
    if checkUnitTests then
      some <$> importModules #[{ module := `UnitTests.GeometryCases, importAll := true }] {}
    else
      pure none

  let mut errors : List String := []
  let mut checkedTheorems := 0
  let mut checkedTests := 0
  for card in cards do
    if card.status == "proved" then
      match card.theoremName with
      | none =>
        errors := s!"    - {card.file}: status `proved` missing `bindings.theorem`" :: errors
      | some thmStr =>
        let thmName := parseName thmStr
        if !(`Proofs).isPrefixOf thmName then
          errors := s!"    - {card.file}: theorem `{thmStr}` must reside under `Proofs.*`" :: errors
        else
          match proofsEnv.find? thmName with
          | some (.thmInfo _) => checkedTheorems := checkedTheorems + 1
          | some _ =>
            errors := s!"    - {card.file}: `{thmStr}` exists in `Proofs` but is not a kernel theorem (`thmInfo`)" :: errors
          | none =>
            errors := s!"    - {card.file}: kernel could not resolve theorem `{thmStr}` in `Proofs`" :: errors
    if let some unitEnv := unitEnv? then
      if card.status == "formalized_test" || card.status == "proved" then
        match card.unitTest with
        | none =>
          errors := s!"    - {card.file}: status `{card.status}` missing `bindings.unit_test`" :: errors
        | some testStr =>
          let testName := parseName testStr
          if !(`UnitTests).isPrefixOf testName then
            errors := s!"    - {card.file}: unit_test `{testStr}` must reside under `UnitTests.*`" :: errors
          else
            match unitEnv.find? testName with
            | some (.defnInfo _) => checkedTests := checkedTests + 1
            | some _ =>
              errors := s!"    - {card.file}: `{testStr}` exists in `UnitTests` but is not a definition (`defnInfo`)" :: errors
            | none =>
              errors := s!"    - {card.file}: kernel could not resolve unit test `{testStr}` in `UnitTests`" :: errors

  if !errors.isEmpty then
    throw <| IO.userError s!"[LEDGER AUDIT FAIL]:\n{String.intercalate "\n" errors.reverse}"
  let testSummary := if checkUnitTests then s!", {checkedTests} UnitTests defs" else ""
  IO.println s!"  ✔ Ledger Kernel Bindings: verified {cards.length} cards ({checkedTheorems} Proofs theorems{testSummary}) directly via compiled Environment."

end Verify.LedgerAudit
