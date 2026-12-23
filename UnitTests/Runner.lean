import UnitTests.Snapshots
import UnitTests.Unit.Fields
import UnitTests.Unit.Projective
import UnitTests.Unit.Affine
import UnitTests.Unit.SpecAndCanonical
import UnitTests.Unit.Configurations
import UnitTests.Unit.Rational
import UnitTests.Unit.Moulton
import UnitTests.Properties.IncidenceProps
import UnitTests.Properties.AffineAndFanoProps
import UnitTests.Properties.ConfigurationProps
import UnitTests.Properties.RationalProps
import UnitTests.Properties.MoultonProps
import UnitTests.Properties.Falsification
import UnitTests.GeometryCases

/-!
# UnitTests.Runner (Tiers 2, 3, 4 Orchestrator)
-/

namespace UnitTests

/-- Runs Tiers 2, 3, and 4 of the Phosphene DFT Test Pyramid. -/
def runAll : IO Unit := do
  IO.println "=== Realizations UnitTests Runner (Tiers 2–4) ==="
  IO.println "Tier 2 — Fine-Grained Unit & Exhaustive Oracles..."
  UnitTests.Unit.Fields.runFieldUnitTests
  UnitTests.Unit.Projective.runProjectiveUnitTests
  UnitTests.Unit.Affine.runAffineUnitTests
  UnitTests.Unit.SpecAndCanonical.runSpecAndCanonicalTests
  UnitTests.Unit.Configurations.runConfigurationUnitTests
  UnitTests.Unit.Rational.runRationalUnitTests
  UnitTests.Unit.Moulton.runMoultonUnitTests
  IO.println ""
  IO.println "Tier 3a — Plausible Differential Cross-Checks (Realizations == Spec) & Configurations..."
  UnitTests.Properties.runIncidencePropertyTests
  UnitTests.Properties.runAffineAndFanoPropertyTests
  UnitTests.Properties.runConfigurationPropertyTests
  UnitTests.Properties.runRationalPropertyTests
  UnitTests.Properties.runMoultonPropertyTests
  IO.println ""
  IO.println "Tier 3b — Plausible Active Counterexample Falsification..."
  UnitTests.Properties.runFalsificationTests
  IO.println ""
  IO.println "Tier 4 — Ledger-Bound Geometric Touchstones (All 4 Categories)..."
  UnitTests.GeometryCases.fano_plane_counts
  UnitTests.GeometryCases.f3_plane_counts
  UnitTests.GeometryCases.f5_plane_counts
  UnitTests.GeometryCases.fano_diagonal_collinearity
  UnitTests.GeometryCases.f3_diagonal_non_collinearity
  UnitTests.GeometryCases.affine_descent_parallelism_fano
  UnitTests.GeometryCases.pappus_f3_witness
  UnitTests.GeometryCases.moulton_desargues_counterexample
  UnitTests.GeometryCases.conic_ideal_trichotomy_f5
  IO.println ""
  IO.println "All Tier 2–4 unit, differential property, falsification, and touchstone suites passed cleanly."

end UnitTests
