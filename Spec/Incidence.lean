module

@[expose] public section

/-!
# Spec.Incidence (Layer 1b — Sovereign Coordinate-Free Executable Incidence Spec)

Following AWS Cedar (`Cedar/Spec/`) and Semple & Kneebone (*Algebraic Projective Geometry*):
- Pure Lean 4 `Init` (zero external dependencies, zero coordinates, zero proofs/tactics).
- 100% computable (`0 noncomputable`) reference operational semantics for finite incidence.
- Fast algebraic coordinate implementations in `Realizations/` are differentially cross-tested
  against this sovereign reference spec and proved sound against `Theory/` via `Proofs/`.
-/

namespace Spec

/-- Coordinate-free finite incidence specification over carrier types `P` (points) and `L` (lines). -/
structure FiniteIncidence (P L : Type) where
  /-- Exhaustive list of points in the finite incidence space. -/
  pts : List P
  /-- Exhaustive list of lines in the finite incidence space. -/
  lns : List L
  /-- Decidable primitive incidence relation `p I l`. -/
  inc : P → L → Bool

namespace FiniteIncidence

/-- Syntactic duality involution exchanging points and lines and transposing incidence. -/
def dual {P L : Type} (S : FiniteIncidence P L) : FiniteIncidence L P where
  pts := S.lns
  lns := S.pts
  inc := fun l p => S.inc p l

/-- All points incident with a given line `l`. -/
def pointsOnLine {P L : Type} (S : FiniteIncidence P L) (l : L) : List P :=
  S.pts.filter fun p => S.inc p l

/-- All lines incident with a given point `p`. -/
def linesThroughPoint {P L : Type} (S : FiniteIncidence P L) (p : P) : List L :=
  S.lns.filter fun l => S.inc p l

/-- Reference relational join: unique line incident with distinct points `p` and `q`. -/
def join {P L : Type} [DecidableEq P] (S : FiniteIncidence P L) (p q : P) : Option L :=
  if p == q then none
  else
    match S.lns.filter fun l => S.inc p l && S.inc q l with
    | [l] => some l
    | _   => none

/-- Reference relational meet: unique point incident with distinct lines `l` and `m`. -/
def meet {P L : Type} [DecidableEq L] (S : FiniteIncidence P L) (l m : L) : Option P :=
  if l == m then none
  else
    match S.pts.filter fun p => S.inc p l && S.inc p m with
    | [p] => some p
    | _   => none

/-- Reference collinearity: three points lie on some common line in `S.lns`. -/
def collinear {P L : Type} (S : FiniteIncidence P L) (p q r : P) : Bool :=
  S.lns.any fun l => S.inc p l && S.inc q l && S.inc r l

/-- Reference concurrence: three lines pass through some common point in `S.pts`. -/
def concurrent {P L : Type} (S : FiniteIncidence P L) (l m n : L) : Bool :=
  S.pts.any fun p => S.inc p l && S.inc p m && S.inc p n

end FiniteIncidence

end Spec
