import UnitTests.GeometryCases

/-!
# RealizationsUnitTests Runner

Executable test driver for Realizations and Ledger Touchstones.
Follows AWS Cedar VGD test suite design.
-/

def main : IO Unit := do
  IO.println "=== Realizations UnitTests Runner ==="
  IO.println "Running touchstone suites..."
  UnitTests.GeometryCases.fano_plane_counts
  UnitTests.GeometryCases.f3_plane_counts
  UnitTests.GeometryCases.fano_diagonal_collinearity
  UnitTests.GeometryCases.f3_diagonal_non_collinearity
  UnitTests.GeometryCases.affine_descent_parallelism_fano
  IO.println ""
  IO.println "All touchstones passed successfully (5 checks)."
