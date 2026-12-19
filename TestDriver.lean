import Verify.Hygiene
import Verify.ModuleGraph
import Verify.Lint
import Verify.AxiomAudit
import Verify.Challenge
import Verify.Solution
import UnitTests.Runner

/-!
# TestDriver (`lake test` — Unified 5-Tier Phosphene DFT Pyramid Runner)

Orchestrates the entire 5-tier DFT Test Pyramid bottom-to-top in one offline command
without introducing any dependency between `Verify/` and `UnitTests/`:
- Tier 1: Static hygiene (`<= 100` lines), `ModuleGraph` (pure-`Init` core & Layer 1 disjointness),
          Batteries static `Lint` & `#guard_msgs` / `fail_if_success` `Snapshots` (compile-time).
- Tier 2: Fine-grained unit & exhaustive reflection oracles (`F2`, `F3`, `F5`).
- Tier 3: Generative `Plausible` Seam 2 cross-checks & active counterexample falsification.
- Tier 4: Ledger-bound geometric touchstones (`CHAR-001`, `CHAR-002`, `DESCENT-001`).
- Tier 5: Kernel `AxiomAudit` (0 `sorryAx`, 0 `noncomputable` in `Realizations`) & `Challenge`/`Solution` contracts.
-/

private def checkContract (label : String) {b : Bool} (_h : b = true) : IO Unit :=
  IO.println s!"  ✔ {label}: PASSED (kernel-checked theorem)"

def main : IO Unit := do
  IO.println "=================================================================="
  IO.println "  phosphene/realizations — Unified 5-Tier Phosphene DFT Pyramid"
  IO.println "=================================================================="
  IO.println ""
  IO.println "[Tier 1] Static Hygiene, ModuleGraph, Lint & Compile-Time Snapshots..."
  Verify.Hygiene.runAudit
  Verify.ModuleGraph.runAudit
  IO.println "  ✔ Batteries Lint & Tier 1 Snapshots: PASSED (compile-time under warningAsError)"
  IO.println ""
  UnitTests.runAll
  IO.println ""
  IO.println "[Tier 5] Kernel Axiom Audit, Computability & Public Contracts..."
  Verify.Audit.runAudit
  checkContract "Contract 1 (Fano Cardinality)" Verify.Solution.fanoCardinalitySolution
  checkContract "Contract 2 (Affine Parallelism)" Verify.Solution.affineParallelismSolution
  IO.println ""
  IO.println "=================================================================="
  IO.println "  ALL 5 PHOSPHENE DFT TIERS PASSED CLEANLY"
  IO.println "=================================================================="
