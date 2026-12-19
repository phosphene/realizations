import UnitTests.GeometryCases

/-!
# UnitTests.Main

CLI driver orchestrating the execution of concrete geometric touchstone suites.
-/

def main : IO Unit := do
  IO.println "=== Realizations UnitTests Runner ==="
  IO.println "Running touchstone suites..."

  UnitTests.GeometryCases.fano_plane_counts
  UnitTests.GeometryCases.fano_diagonal_collinearity
  UnitTests.GeometryCases.affine_descent_parallelism_fano

  IO.println "\nAll touchstones passed successfully (3 checks)."
