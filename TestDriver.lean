import Verify.Hygiene
import Verify.ModuleGraph
import Verify.Lint
import Verify.AxiomAudit
import Verify.Comparator
import Verify.LedgerAudit
import Verify.Challenge
import Verify.Solution
import UnitTests.Runner

/-!
# TestDriver (`lake test` — Unified 5-Tier Phosphene DFT Pyramid Runner)
-/

private def checkPropContract (label : String) {P : Prop} (_h : P) : IO Unit :=
  IO.println s!"  ✔ {label}: PASSED (kernel-checked theorem)"

def main : IO Unit := do
  IO.println "=================================================================="
  IO.println "  phosphene/realizations — Unified 5-Tier Phosphene DFT Pyramid"
  IO.println "=================================================================="
  IO.println ""
  IO.println "[Tier 1] Static Hygiene, Orphan Check, ModuleGraph, Lint & Snapshots..."
  Verify.Hygiene.runAudit
  Verify.ModuleGraph.runAudit
  IO.println "  ✔ Batteries Lint & Tier 1 Snapshots: PASSED (compile-time under warningAsError)"
  IO.println ""
  UnitTests.runAll
  IO.println ""
  IO.println "[Tier 5] Kernel Axiom Audit, Comparator, Ledger Bindings & Public Contracts..."
  Verify.Audit.runAudit
  Verify.Comparator.runAudit
  Verify.LedgerAudit.runAudit (checkUnitTests := true)
  checkPropContract "Contract 1 (Purely Synthetic Projective Duality)" Verify.Solution.syntheticDualitySolution
  checkPropContract "Contract 2 (Purely Synthetic Playfair's Axiom)" Verify.Solution.syntheticPlayfairSolution
  checkPropContract "Contract 3 (Synthetic Desargues Duality Involution)" Verify.Solution.dualDesarguesSolution
  checkPropContract "Contract 4 (ℙ²(𝔽₂) Bilinear ProjectivePlane Soundness)" Verify.Solution.f2ProjectivePlaneSolution
  checkPropContract "Contract 5 (ℙ²(𝔽₃) Bilinear ProjectivePlane Soundness)" Verify.Solution.f3ProjectivePlaneSolution
  checkPropContract "Contract 6 (ℙ²(𝔽₅) Bilinear ProjectivePlane Soundness)" Verify.Solution.f5ProjectivePlaneSolution
  checkPropContract "Contract 7 (Raw PointCoordinates F2 Sharpness Obstruction)" Verify.Solution.rawPointCoordinatesObstructionSolution
  checkPropContract "Contract 8 (Two-Sided Syntactic Independence of Fano)" Verify.Solution.fanoIndependenceSolution
  checkPropContract "Contract 9 (Universal Desargues's Theorem on ℙ²(𝔽₃) & ℙ²(𝔽₅))" Verify.Solution.desarguesUniversalSolution
  checkPropContract "Contract 10 (Universal Pappus's Theorem on ℙ²(𝔽₃) & ℙ²(𝔽₅))" Verify.Solution.pappusUniversalSolution
  checkPropContract "Contract 11 (COORD-001 Pappus Hexagon Witness in ℙ²(𝔽₃))" Verify.Solution.pappusF3WitnessSolution
  checkPropContract "Contract 12 (IDEAL-001 Conic Circular Points & 6/15/10 Trichotomy)" Verify.Solution.conicIdealTrichotomySolution
  checkPropContract "Contract 13 (Purely Synthetic Von Staudt Tangent Theorem)" Verify.Solution.syntheticPolarityTangentSolution
  checkPropContract "Contract 14 (Von Staudt Conic Characteristic Bifurcation)" Verify.Solution.vonStaudtConicBifurcationSolution
  checkPropContract "Contract 15 (Infinite Rational Plane ℙ²(ℚ) — All 5 Universal Theorems)" Verify.Solution.rationalPlaneUniversalSolution
  checkPropContract "Contract 16 (Two-Sided Syntactic Independence of Desargues via ℙ²(ℚ) & ℳ(ℚ))" Verify.Solution.desarguesIndependenceSolution
  checkPropContract "Contract 17 (Fano Cardinality)" Verify.Solution.fanoCardinalitySolution
  checkPropContract "Contract 18 (Affine Parallelism)" Verify.Solution.affineParallelismSolution
  IO.println ""
  IO.println "=================================================================="
  IO.println "  ALL 5 PHOSPHENE DFT TIERS PASSED CLEANLY"
  IO.println "=================================================================="
