import Verify.Hygiene
import Verify.ModuleGraph
import Verify.Lint
import Verify.AxiomAudit
import Verify.Challenge
import Verify.Solution

/-!
# Verify / Main Runner

Entrypoint for the `Verify` gate in `phosphene/realizations` (`lake exe RealizationsVerify`).
Executes:
1. Source hygiene & `<= 100`-line micro-module audit (`Verify.Hygiene`).
2. Kernel import DAG & pure-`Init` core dependency purity audit (`Verify.ModuleGraph`).
3. Kernel axiom & strict `Realizations` computability audit (`Verify.Audit`).
4. Public Challenge/Solution contract verification bound directly to kernel-checked theorems.
-/

private def checkContract (label : String) {b : Bool} (_h : b = true) : IO Unit :=
  IO.println s!"  ✔ {label}: PASSED (kernel-checked theorem)"

def main : IO Unit := do
  IO.println "=== Realizations Verification Gate (Phosphene DFT) ==="
  IO.println "1. Running Source Hygiene & Micro-Module Budget Audit..."
  Verify.Hygiene.runAudit
  IO.println ""
  IO.println "2. Running Kernel Module Graph & Core Purity Audit..."
  Verify.ModuleGraph.runAudit
  IO.println ""
  IO.println "3. Running Kernel Axiom & Computability Audit..."
  Verify.Audit.runAudit
  IO.println ""
  IO.println "4. Checking Public Verification Contracts (Challenge/Solution)..."
  checkContract "Contract 1 (Fano Cardinality)" Verify.Solution.fanoCardinalitySolution
  checkContract "Contract 2 (Affine Parallelism)" Verify.Solution.affineParallelismSolution
  IO.println ""
  IO.println "All verification audits and public contracts cleared successfully."
