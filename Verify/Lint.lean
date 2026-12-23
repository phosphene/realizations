import Theory
import Spec
import Realizations
import Proofs
import Batteries.Tactic.Lint

/-!
# Verify.Lint (Tier 1 — Static Batteries Linters)

Runs silent Batteries linters across all four pure-`Init` core libraries
(`Theory`, `Spec`, `Realizations`, `Proofs`). Fails compilation under `warningAsError = true`.
Includes `unusedArguments` (verified clean across all four core libraries including derived
`DecidableEq`/`Repr` instances in `Spec` and `Realizations`; `dupNamespace` is not present
in Batteries `v4.36.0`).
-/

#lint- only impossibleInstance nonClassInstance simpNF simpComm checkType synTaut unusedHavesSuffices unusedArguments in Theory
#lint- only impossibleInstance nonClassInstance simpNF simpComm checkType synTaut unusedHavesSuffices unusedArguments in Spec
#lint- only impossibleInstance nonClassInstance simpNF simpComm checkType synTaut unusedHavesSuffices unusedArguments in Realizations
#lint- only impossibleInstance nonClassInstance simpNF simpComm checkType synTaut unusedHavesSuffices unusedArguments in Proofs

/-! ## Constructive P2 API Parity Oracles (`Proofs.Projective` == `Realizations.Canonical`) -/

section ConstructiveApiParity

open Realizations Realizations.ProjectivePlane Proofs.Canonical Proofs.Projective

private def checkConstructiveJoinMeetParity (F : Type) [FiniteComputableField F]
    [Proofs.Algebra.LawfulField F] : Bool :=
  let pts : List (HomogeneousPoint F) :=
    (allPoints F).filterMap fun p => if h : isCanonicalPoint p = true then some ⟨p, h⟩ else none
  let lns : List (HomogeneousLine F) :=
    (allLines F).filterMap fun l => if h : isCanonicalLine l = true then some ⟨l, h⟩ else none
  let joinOk := pts.all fun p => pts.all fun q =>
    if h : p = q then true
    else some (joinLine p q h).val == canonicalJoin p.val q.val
  let meetOk := lns.all fun l => lns.all fun m =>
    if h : l = m then true
    else some (meetPoint l m h).val == canonicalMeet l.val m.val
  joinOk && meetOk

#guard some (canonicalPoint (⟨2, 1, 0⟩ : PointCoordinates F3) (by decide)).val =
  normalize (⟨2, 1, 0⟩ : PointCoordinates F3)
#guard some (canonicalPoint (⟨0, 3, 2⟩ : PointCoordinates F5) (by decide)).val =
  normalize (⟨0, 3, 2⟩ : PointCoordinates F5)
#guard some (canonicalLine (⟨2, 1, 0⟩ : LineCoordinates F3) (by decide)).val =
  Realizations.ProjectivePlane.normalizeLine (⟨2, 1, 0⟩ : LineCoordinates F3)
#guard some (canonicalPoint (⟨⟨⟨3, 1⟩, by decide⟩, ⟨⟨4, 1⟩, by decide⟩, ⟨⟨5, 1⟩, by decide⟩⟩ :
    PointCoordinates Proofs.Algebra.Rational.ReducedRational) (by decide)).val =
  normalize (⟨⟨⟨3, 1⟩, by decide⟩, ⟨⟨4, 1⟩, by decide⟩, ⟨⟨5, 1⟩, by decide⟩⟩ :
    PointCoordinates Proofs.Algebra.Rational.ReducedRational)
#guard checkConstructiveJoinMeetParity F2 = true
#guard checkConstructiveJoinMeetParity F3 = true

end ConstructiveApiParity
