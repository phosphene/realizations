import UnitTests.Runner

/-!
# RealizationsUnitTests Entrypoint (`lake exe RealizationsUnitTests`)
-/

def main : IO Unit :=
  UnitTests.runAll
