import Verify.Hygiene
import Verify.ModuleGraph
import Verify.Lint
import Verify.AxiomAudit
import Verify.Challenge
import Verify.Solution

/-!
# Verify / Main Runner (`lake exe RealizationsVerify`)

Executes Tiers 1 & 5 of the Phosphene DFT Verification Gate.
-/

private def checkPropContract (label : String) {P : Prop} (_h : P) : IO Unit :=
  IO.println s!"  ✔ {label}: PASSED (kernel-checked theorem)"

def main : IO Unit := do
  IO.println "=== Realizations Verification Gate (Phosphene DFT) ==="
  IO.println "1. Running Source Hygiene, Micro-Module Budget & Orphan-Module Audit..."
  Verify.Hygiene.runAudit
  IO.println ""
  IO.println "2. Running Kernel Module Graph & Three-Way Layer 1 Purity Audit..."
  Verify.ModuleGraph.runAudit
  IO.println ""
  IO.println "3. Running Kernel Axiom & Computability Audit..."
  Verify.Audit.runAudit
  IO.println ""
  IO.println "4. Checking Public Verification Contracts (Challenge/Solution)..."
  checkPropContract "Contract 1 (Purely Synthetic Projective Duality)"
    Verify.Solution.syntheticDualitySolution
  checkPropContract "Contract 2 (Purely Synthetic Playfair's Axiom)"
    Verify.Solution.syntheticPlayfairSolution
  checkPropContract "Contract 3 (ℙ²(𝔽₂) Bilinear ProjectivePlane Soundness)"
    Verify.Solution.f2ProjectivePlaneSolution
  checkPropContract "Contract 4 (ℙ²(𝔽₃) Bilinear ProjectivePlane Soundness)"
    Verify.Solution.f3ProjectivePlaneSolution
  checkPropContract "Contract 5 (Raw Point3 F2 Sharpness Obstruction)"
    Verify.Solution.rawPoint3ObstructionSolution
  checkPropContract "Contract 6 (Two-Sided Syntactic Independence of Fano's Axiom)"
    Verify.Solution.fanoIndependenceSolution
  checkPropContract "Contract 7 (Fano Cardinality)"
    Verify.Solution.fanoCardinalitySolution
  checkPropContract "Contract 8 (Affine Parallelism)"
    Verify.Solution.affineParallelismSolution
  IO.println ""
  IO.println "All verification audits and public contracts cleared successfully."
