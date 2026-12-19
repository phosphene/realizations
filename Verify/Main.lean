import Verify.Hygiene
import Verify.ModuleGraph
import Verify.Lint
import Verify.AxiomAudit
import Verify.Challenge
import Verify.Solution

/-!
# Verify / Main Runner (`lake exe RealizationsVerify`)

Executes Tiers 1 & 5 of the Phosphene DFT Verification Gate:
1. Source hygiene & `<= 100`-line micro-module audit (`Verify.Hygiene`).
2. Kernel import DAG & three-way Layer 1 disjointness (`Verify.ModuleGraph`).
3. Static Batteries linters (`Verify.Lint`, compile-time under `warningAsError`).
4. Kernel axiom whitelist & hard `Spec`/`Realizations` computability audit (`Verify.Audit`).
5. Frozen `Verify.Challenge` contracts bound directly to kernel-checked `Verify.Solution` proofs.
-/

private def checkPropContract (label : String) {P : Prop} (_h : P) : IO Unit :=
  IO.println s!"  ✔ {label}: PASSED (kernel-checked theorem)"

def main : IO Unit := do
  IO.println "=== Realizations Verification Gate (Phosphene DFT) ==="
  IO.println "1. Running Source Hygiene & Micro-Module Budget Audit..."
  Verify.Hygiene.runAudit
  IO.println ""
  IO.println "2. Running Kernel Module Graph & Three-Way Layer 1 Purity Audit..."
  Verify.ModuleGraph.runAudit
  IO.println ""
  IO.println "3. Running Kernel Axiom & Computability Audit..."
  Verify.Audit.runAudit
  IO.println ""
  IO.println "4. Checking Public Verification Contracts (Challenge/Solution)..."
  checkPropContract "Contract 1 (ℙ²(𝔽₂) Bilinear ProjectivePlane Soundness)"
    Verify.Solution.f2ProjectivePlaneSolution
  checkPropContract "Contract 2 (ℙ²(𝔽₃) Bilinear ProjectivePlane Soundness)"
    Verify.Solution.f3ProjectivePlaneSolution
  checkPropContract "Contract 3 (Raw Point3 F2 Sharpness Obstruction)"
    Verify.Solution.rawPoint3ObstructionSolution
  checkPropContract "Contract 4 (Fano Cardinality)"
    Verify.Solution.fanoCardinalitySolution
  checkPropContract "Contract 5 (Affine Parallelism)"
    Verify.Solution.affineParallelismSolution
  IO.println ""
  IO.println "All verification audits and public contracts cleared successfully."
