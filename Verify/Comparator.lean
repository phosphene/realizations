import Lean

/-!
# Verify.Comparator (Tier 5 — In-Tree Contract Signature & Safety Comparator)

Inspects the compiled environment of `Verify.Solution` against `Verify.Challenge`:
1. Verifies every expected contract theorem exists in `Verify.Solution` as a `theoremInfo`
   (not an `axiomInfo`, `opaqueInfo`, or `unsafe`/`partial` definition).
2. Verifies exact structural type equality between each solution theorem and its frozen
   target contract constant in `Verify.Challenge` (universe level & expression hygiene).
-/

namespace Verify.Comparator

open Lean

private def expectedContracts : List (Name × Name) :=
  [ (`Verify.Solution.syntheticDualitySolution,      `Verify.Challenge.SyntheticDualityContract),
    (`Verify.Solution.syntheticPlayfairSolution,     `Verify.Challenge.SyntheticPlayfairContract),
    (`Verify.Solution.dualDesarguesSolution,         `Verify.Challenge.DualDesarguesInvolutiveContract),
    (`Verify.Solution.f2ProjectivePlaneSolution,              `Verify.Challenge.F2ProjectivePlaneContract),
    (`Verify.Solution.f3ProjectivePlaneSolution,              `Verify.Challenge.F3ProjectivePlaneContract),
    (`Verify.Solution.f5ProjectivePlaneSolution,              `Verify.Challenge.F5ProjectivePlaneContract),
    (`Verify.Solution.rawPointCoordinatesObstructionSolution, `Verify.Challenge.RawPointCoordinatesObstructionContract),
    (`Verify.Solution.fanoIndependenceSolution,               `Verify.Challenge.FanoIndependenceContract),
    (`Verify.Solution.desarguesUniversalSolution,             `Verify.Challenge.DesarguesUniversalContract),
    (`Verify.Solution.pappusUniversalSolution,                `Verify.Challenge.PappusUniversalContract),
    (`Verify.Solution.pappusF3WitnessSolution,                `Verify.Challenge.PappusF3WitnessContract),
    (`Verify.Solution.conicIdealTrichotomySolution,           `Verify.Challenge.ConicIdealTrichotomyContract),
    (`Verify.Solution.syntheticPolarityTangentSolution,       `Verify.Challenge.SyntheticPolarityTangentContract),
    (`Verify.Solution.vonStaudtConicBifurcationSolution,      `Verify.Challenge.VonStaudtConicBifurcationContract),
    (`Verify.Solution.rationalPlaneUniversalSolution,         `Verify.Challenge.RationalPlaneUniversalContract),
    (`Verify.Solution.desarguesIndependenceSolution,          `Verify.Challenge.DesarguesIndependenceContract) ]

/-- Runs structural contract comparison between `Verify.Solution` and `Verify.Challenge`. -/
def runAudit : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Verify.Solution, importAll := true }] {}
  for (solName, chalName) in expectedContracts do
    match env.find? solName, env.find? chalName with
    | some (.thmInfo sInfo), some _ =>
      if sInfo.levelParams != [] then
        throw <| IO.userError s!"[COMPARATOR FAIL] `{solName}` has unexpected universe parameters."
      let expectedType := Expr.const chalName []
      if sInfo.type != expectedType then
        throw <| IO.userError
          s!"[COMPARATOR FAIL] `{solName}` type mismatch: expected `{chalName}`, got `{sInfo.type}`."
    | _, none =>
      throw <| IO.userError s!"[COMPARATOR FAIL] Missing challenge contract `{chalName}`."
    | none, _ =>
      throw <| IO.userError s!"[COMPARATOR FAIL] Missing solution theorem `{solName}`."
    | some _, _ =>
      throw <| IO.userError s!"[COMPARATOR FAIL] `{solName}` is not a kernel theorem (`thmInfo`)."
  IO.println s!"  ✔ Contract Comparator: verified {expectedContracts.length} frozen Challenge/Solution theorem bindings (exact type & safety parity)."

end Verify.Comparator
