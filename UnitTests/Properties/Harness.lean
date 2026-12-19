import Plausible

/-!
# UnitTests.Properties.Harness (Tier 3 — Plausible Property & Falsification Runner)

Modeled on `phosphene/exact` (`Tests/Properties/Harness.lean`):
- `assertPlausible`: asserts `Plausible.Testable.checkIO` succeeds across `numInst` samples.
- `assertFalsified`: asserts `Plausible.Testable.checkIO` actively discovers a counterexample
  to a false strengthening (preventing vacuous generators or weak assertions).
-/

namespace UnitTests.Properties

open Plausible
open Plausible.Decorations

/-- Asserts that `p` passes `Plausible` randomized testing (deterministic seed for CI parity). -/
def assertPlausible (name : String) (p : Prop)
    (numInst : Nat := 100) (seed : Nat := 20261219)
    (p' : DecorationsOf p := by mk_decorations) [Testable p'] : IO Unit := do
  let cfg : Configuration := { numInst := numInst, maxSize := 20, randomSeed := some seed, quiet := true }
  match ← Testable.checkIO p' cfg with
  | TestResult.success _ =>
    IO.println s!"  ✔ Tier 3 Plausible ({name}): passed {numInst} samples."
  | TestResult.gaveUp n =>
    throw <| IO.userError s!"[PLAUSIBLE GAVE UP] {name}: gave up after {n} discarded samples."
  | TestResult.failure _ xs n =>
    throw <| IO.userError s!"[PLAUSIBLE FAIL] {name} refuted after {n} shrinks: {String.intercalate ", " xs}"

/-- Negative / falsification test: asserts that `Plausible` actively finds a counterexample to `p`. -/
def assertFalsified (name : String) (p : Prop)
    (numInst : Nat := 100) (seed : Nat := 20261219)
    (p' : DecorationsOf p := by mk_decorations) [Testable p'] : IO Unit := do
  let cfg : Configuration := { numInst := numInst, maxSize := 20, randomSeed := some seed, quiet := true }
  match ← Testable.checkIO p' cfg with
  | TestResult.failure _ xs _ =>
    IO.println s!"  ✔ Tier 3 Falsification ({name}): counterexample found ({String.intercalate "; " xs})."
  | TestResult.success _ =>
    throw <| IO.userError s!"[FALSIFICATION FAIL] {name}: expected counterexample, but Plausible reported success!"
  | TestResult.gaveUp n =>
    throw <| IO.userError s!"[FALSIFICATION GAVE UP] {name}: gave up after {n} samples."

end UnitTests.Properties
