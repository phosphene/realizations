module

public import Spec.Incidence

@[expose] public section

/-!
# Spec.Checks (Layer 1b — Sovereign Executable Axiom & Configuration Oracles)

Coordinate-free executable checkers for the three `ProjectivePlane` axioms and
Fano's complete-quadrangle diagonal configuration, in pure Lean 4 `Init`.
These boolean oracles serve simultaneously as:
1. Reference executable checks in `UnitTests/`.
2. The computational reflection predicate for `Proofs.SpecSoundness` (`Spec → Theory`).
-/

namespace Spec.FiniteIncidence

/-- Axiom 1 executable checker: every pair of distinct points lies on a unique line. -/
def checkUniqueJoin {P L : Type} [DecidableEq P] (S : FiniteIncidence P L) : Bool :=
  S.pts.all fun p₁ =>
    S.pts.all fun p₂ =>
      if p₁ == p₂ then true
      else (S.lns.filter fun l => S.inc p₁ l && S.inc p₂ l).length == 1

/-- Axiom 2 executable checker: every pair of distinct lines meets at a unique point. -/
def checkUniqueMeet {P L : Type} [DecidableEq L] (S : FiniteIncidence P L) : Bool :=
  S.lns.all fun l₁ =>
    S.lns.all fun l₂ =>
      if l₁ == l₂ then true
      else (S.pts.filter fun p => S.inc p l₁ && S.inc p l₂).length == 1

/-- Axiom 3 executable checker: four explicit points are pairwise distinct with no three collinear. -/
def checkFrame {P L : Type} [DecidableEq P] (S : FiniteIncidence P L)
    (p₁ p₂ p₃ p₄ : P) : Bool :=
  (p₁ != p₂) && (p₁ != p₃) && (p₁ != p₄) &&
  (p₂ != p₃) && (p₂ != p₄) && (p₃ != p₄) &&
  !S.collinear p₁ p₂ p₃ && !S.collinear p₁ p₂ p₄ &&
  !S.collinear p₁ p₃ p₄ && !S.collinear p₂ p₃ p₄

/-- Combined executable oracle for all three `ProjectivePlane` axioms. -/
def checkProjectivePlane {P L : Type} [DecidableEq P] [DecidableEq L]
    (S : FiniteIncidence P L) (p₁ p₂ p₃ p₄ : P) : Bool :=
  S.checkUniqueJoin && S.checkUniqueMeet && S.checkFrame p₁ p₂ p₃ p₄

/-- Executable Fano check on a specific quadrangle `(a, b, c, d)`:
    true iff the three diagonal points exist and are NOT collinear. -/
def checkFanoQuad {P L : Type} [DecidableEq P] [DecidableEq L]
    (S : FiniteIncidence P L) (a b c d : P) : Bool :=
  match S.join a b, S.join c d, S.join a c, S.join b d, S.join a d, S.join b c with
  | some ab, some cd, some ac, some bd, some ad, some bc =>
    match S.meet ab cd, S.meet ac bd, S.meet ad bc with
    | some p, some q, some r => !S.collinear p q r
    | _, _, _ => false
  | _, _, _, _, _, _ => false

end Spec.FiniteIncidence
