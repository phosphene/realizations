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
- Tier 1: Hygiene (`<= 100` lines), `ModuleGraph` (three-way Layer 1 disjointness & pure-`Init` core),
          Batteries static `Lint` & `#guard_msgs` / `fail_if_success` `Snapshots` (compile-time).
- Tier 2: Fine-grained unit & exhaustive oracles (`FiniteFields`, `ProjectivePlane`, `AffineChart`, `Spec`, `Canonical`).
- Tier 3: Generative `Plausible` Cedar differential checks (`Realizations == Spec`) & active falsification.
- Tier 4: Ledger-bound geometric touchstones (`CHAR-001`, `CHAR-002`, `DESCENT-001`).
- Tier 5: Kernel `AxiomAudit` (0 `sorryAx`, 0 `noncomputable` in `Spec` & `Realizations`) & frozen `Challenge`/`Solution` contracts.
-/

private def checkPropContract (label : String) {P : Prop} (_h : P) : IO Unit :=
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
  IO.println "=================================================================="
  IO.println "  ALL 5 PHOSPHENE DFT TIERS PASSED CLEANLY"
  IO.println "=================================================================="
