import Lean

/-!
# Verify.Hygiene (Tier 1 — UTF-8, Control Chars & `<= 100`-Line Micro-Module Cap)

Audits every `.lean` file across the repository and enforces the strict `<= 100`-line
micro-module budget across all four pure-`Init` core libraries (`Theory/`, `Spec/`,
`Realizations/`, `Proofs/`).
-/

namespace Verify.Hygiene

/-- Maximum allowed line count for micro-modules in core libraries. -/
def maxMicroModuleLines : Nat := 100

private def checkFileEncoding (path : System.FilePath) (enforceLineCap : Bool) : IO Unit := do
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
    if enforceLineCap then
      let lineCount := (text.splitOn "\n").length - (if text.endsWith "\n" then 1 else 0)
      if lineCount > maxMicroModuleLines then
        throw <| IO.userError
          s!"[HYGIENE FAIL] {path} has {lineCount} lines (exceeds DFT cap of {maxMicroModuleLines})"

private def auditSourceTree (root : System.FilePath) (enforceLineCap : Bool) : IO Unit := do
  let mut count := 0
  for entry in (← root.walkDir) do
    if entry.extension == some "lean" then
      count := count + 1
      checkFileEncoding entry enforceLineCap
  let capMsg := if enforceLineCap then s!", all <= {maxMicroModuleLines} lines" else ""
  IO.println s!"  ✔ Hygiene `{root}`: audited {count} files (valid UTF-8, zero control chars{capMsg})."

/-- Runs source hygiene and micro-module line-budget checks across the repository. -/
def runAudit : IO Unit := do
  for rootFile in #["Theory.lean", "Spec.lean", "Realizations.lean", "Proofs.lean",
                    "UnitTests.lean", "Verify.lean", "TestDriver.lean"] do
    checkFileEncoding rootFile false
  auditSourceTree "Theory" true
  auditSourceTree "Spec" true
  auditSourceTree "Realizations" true
  auditSourceTree "Proofs" true
  auditSourceTree "UnitTests" false
  auditSourceTree "Verify" false

end Verify.Hygiene
