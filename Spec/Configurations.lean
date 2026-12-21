module

public import Spec.Incidence

@[expose] public section

/-!
# Spec.Configurations (Layer 1b — Sovereign Executable Desargues, Pappus & Conic Oracles)

Pure-`Init`, coordinate-free executable reference checkers for Desargues's theorem,
Pappus's hexagon theorem, and line-conic intersection counts (AWS Cedar `Spec/` style,
zero coordinates, zero proofs/tactics, `0 noncomputable`).
-/

namespace Spec.FiniteIncidence

/-- Executable non-degenerate triangle check. -/
def checkTriangle {P L : Type} [DecidableEq P] (S : FiniteIncidence P L)
    (a b c : P) : Bool :=
  (a != b) && (a != c) && (b != c) && !S.collinear a b c

/-- Executable Desargues checker: verifies that two triangles perspective from `o`
    have collinear corresponding side-intersections. -/
def checkDesargues {P L : Type} [DecidableEq P] [DecidableEq L]
    (S : FiniteIncidence P L) (a₁ b₁ c₁ a₂ b₂ c₂ o : P) : Bool :=
  if !S.checkTriangle a₁ b₁ c₁ || !S.checkTriangle a₂ b₂ c₂ then false
  else
    match S.join a₁ a₂, S.join b₁ b₂, S.join c₁ c₂ with
    | some la, some lb, some lc =>
      if la == lb || la == lc || lb == lc then false
      else if !(S.inc o la && S.inc o lb && S.inc o lc) then false
      else
        match S.join a₁ b₁, S.join a₂ b₂, S.join b₁ c₁, S.join b₂ c₂,
              S.join c₁ a₁, S.join c₂ a₂ with
        | some ab1, some ab2, some bc1, some bc2, some ca1, some ca2 =>
          match S.meet ab1 ab2, S.meet bc1 bc2, S.meet ca1 ca2 with
          | some p, some q, some r => S.collinear p q r
          | _, _, _ => false
        | _, _, _, _, _, _ => false
    | _, _, _ => false

/-- Executable Pappus hexagon checker: given `a₁, a₂, a₃ ∈ l \ m` and `b₁, b₂, b₃ ∈ m \ l`,
    verifies that the three cross-meets `a_i b_j ∩ a_j b_i` are collinear. -/
def checkPappus {P L : Type} [DecidableEq P] [DecidableEq L]
    (S : FiniteIncidence P L) (l m : L) (a₁ a₂ a₃ b₁ b₂ b₃ : P) : Bool :=
  let valid :=
    (l != m) &&
    (a₁ != a₂) && (a₁ != a₃) && (a₂ != a₃) &&
    (b₁ != b₂) && (b₁ != b₃) && (b₂ != b₃) &&
    S.inc a₁ l && S.inc a₂ l && S.inc a₃ l &&
    !S.inc a₁ m && !S.inc a₂ m && !S.inc a₃ m &&
    S.inc b₁ m && S.inc b₂ m && S.inc b₃ m &&
    !S.inc b₁ l && !S.inc b₂ l && !S.inc b₃ l
  if !valid then false
  else
    match S.join a₁ b₂, S.join a₂ b₁, S.join a₁ b₃, S.join a₃ b₁,
          S.join a₂ b₃, S.join a₃ b₂ with
    | some u1, some v1, some u2, some v2, some u3, some v3 =>
      match S.meet u1 v1, S.meet u2 v2, S.meet u3 v3 with
      | some p, some q, some r => S.collinear p q r
      | _, _, _ => false
    | _, _, _, _, _, _ => false

/-- Number of points of a subset/conic locus `onConic` incident with line `l`. -/
def conicIntersections {P L : Type} (S : FiniteIncidence P L)
    (onConic : P → Bool) (l : L) : List P :=
  (S.pointsOnLine l).filter onConic

/-- Classification of line-conic incidence: exterior (0), tangent (1), secant (2). -/
inductive ConicLineKind
  | exterior : ConicLineKind
  | tangent  : ConicLineKind
  | secant   : ConicLineKind
  | degenerate : ConicLineKind
  deriving DecidableEq, Repr, Inhabited

/-- Classify line `l` relative to a point locus `onConic`. -/
def classifyConicLine {P L : Type} (S : FiniteIncidence P L)
    (onConic : P → Bool) (l : L) : ConicLineKind :=
  match (S.conicIntersections onConic l).length with
  | 0 => .exterior
  | 1 => .tangent
  | 2 => .secant
  | _ => .degenerate

/-- Single-pass count `(exterior, tangent, secant)` of all lines relative to `onConic`. -/
def conicLineCounts {P L : Type} (S : FiniteIncidence P L)
    (onConic : P → Bool) : Nat × Nat × Nat :=
  let conicPts := S.pts.filter onConic
  S.lns.foldl (fun (ext, tan, sec) l =>
    match (conicPts.filter (fun p => S.inc p l)).length with
    | 0 => (ext + 1, tan, sec)
    | 1 => (ext, tan + 1, sec)
    | 2 => (ext, tan, sec + 1)
    | _ => (ext, tan, sec)) (0, 0, 0)

end Spec.FiniteIncidence
