module

public import Realizations.Rational

@[expose] public section

/-!
# Realizations.Moulton (Layer 1c — Plain-Data Rational Moulton Plane ℳ(ℚ))

Pure-`Init`, proof-free, `0 noncomputable` projective completion of Forest Ray Moulton's
(1902) non-Desarguesian plane over `Rational` using refraction factor `k = 2` for negative
slopes in the right half-plane `x > 0`. Zero quotienting: reduced `MoultonPoint` and
`MoultonLine` records are already unique canonical geometric representatives.
-/

namespace Realizations

/-- Plain-data point of the projective Moulton plane `ℳ(ℚ)`. -/
inductive MoultonPoint where
  | affine (x y : Rational)
  | idealSlope (m : Rational)
  | idealVertical
  deriving DecidableEq, Repr, Inhabited

/-- Plain-data line of the projective Moulton plane `ℳ(ℚ)`. -/
inductive MoultonLine where
  | sloped (m b : Rational)
  | vertical (c : Rational)
  | lineAtInfinity
  deriving DecidableEq, Repr, Inhabited

namespace Moulton

open Realizations.Rational

/-- Computable canonicality predicate: every embedded `Rational` coordinate is reduced. -/
def MoultonPoint.isReduced : MoultonPoint → Bool
  | .affine x y    => Rational.isReduced x && Rational.isReduced y
  | .idealSlope m  => Rational.isReduced m
  | .idealVertical => true

/-- Computable canonicality predicate: every embedded `Rational` coordinate is reduced. -/
def MoultonLine.isReduced : MoultonLine → Bool
  | .sloped m b     => Rational.isReduced m && Rational.isReduced b
  | .vertical c     => Rational.isReduced c
  | .lineAtInfinity => true

/-- Point-coordinate warp `ψ(x) = if x > 0 then 2x else x`. -/
def moultonPsi (x : Rational) : Rational :=
  if Rational.ltBool 0 x then (2 : Rational) * x else x

/-- Slope warp `χ(m) = if m < 0 then 2m else m`. -/
def moultonChi (m : Rational) : Rational :=
  if Rational.ltBool m 0 then (2 : Rational) * m else m

/-- Effective Moulton line ordinate `f_{m,b}(x) = (if m < 0 ∧ x > 0 then 2m else m) * x + b`. -/
def moultonEval (m b x : Rational) : Rational :=
  (if Rational.ltBool m 0 && Rational.ltBool 0 x then (2 : Rational) * m else m) * x + b

/-- Decidable incidence predicate for the projective Moulton plane `ℳ(ℚ)`. -/
def moultonIncidentBool : MoultonPoint → MoultonLine → Bool
  | .affine x y,    .sloped m b     => y == moultonEval m b x
  | .affine x _,    .vertical c     => x == c
  | .affine _ _,    .lineAtInfinity => false
  | .idealSlope m', .sloped m _     => m' == m
  | .idealSlope _,  .vertical _     => false
  | .idealSlope _,  .lineAtInfinity => true
  | .idealVertical, .sloped _ _     => false
  | .idealVertical, .vertical _     => true
  | .idealVertical, .lineAtInfinity => true

/-- Exact computable Moulton join of two distinct affine points. -/
def moultonJoinAffine (x₁ y₁ x₂ y₂ : Rational) : MoultonLine :=
  if x₁ == x₂ then
    .vertical x₁
  else
    let (ax, ay, bx, by_) :=
      if Rational.ltBool x₁ x₂ then (x₁, y₁, x₂, y₂) else (x₂, y₂, x₁, y₁)
    if Rational.leBool ay by_ then
      let m := (by_ - ay) / (bx - ax)
      .sloped m (ay - m * ax)
    else
      let m := (by_ - ay) / (moultonPsi bx - moultonPsi ax)
      .sloped m (ay - m * moultonPsi ax)

/-- Total computable Moulton join of two points (`none` if equal). -/
def moultonJoin (p q : MoultonPoint) : Option MoultonLine :=
  if p == q then none
  else
    match p, q with
    | .affine x₁ y₁, .affine x₂ y₂ => some (moultonJoinAffine x₁ y₁ x₂ y₂)
    | .affine x y, .idealSlope m | .idealSlope m, .affine x y =>
        some (.sloped m (y - moultonEval m 0 x))
    | .affine x _, .idealVertical | .idealVertical, .affine x _ =>
        some (.vertical x)
    | .idealSlope _, .idealSlope _ | .idealSlope _, .idealVertical | .idealVertical, .idealSlope _ =>
        some .lineAtInfinity
    | .idealVertical, .idealVertical => none

/-- Exact computable Moulton meet of two distinct non-vertical lines. -/
def moultonMeetSloped (m₁ b₁ m₂ b₂ : Rational) : MoultonPoint :=
  if m₁ == m₂ then
    .idealSlope m₁
  else
    let xLeft := (b₂ - b₁) / (m₁ - m₂)
    let x := if Rational.leBool xLeft 0 then xLeft else (b₂ - b₁) / (moultonChi m₁ - moultonChi m₂)
    .affine x (moultonEval m₁ b₁ x)

/-- Total computable Moulton meet of two lines (`none` if equal). -/
def moultonMeet (l k : MoultonLine) : Option MoultonPoint :=
  if l == k then none
  else
    match l, k with
    | .sloped m₁ b₁, .sloped m₂ b₂ => some (moultonMeetSloped m₁ b₁ m₂ b₂)
    | .vertical c, .sloped m b | .sloped m b, .vertical c =>
        some (.affine c (moultonEval m b c))
    | .vertical _, .vertical _ => some .idealVertical
    | .sloped m _, .lineAtInfinity | .lineAtInfinity, .sloped m _ => some (.idealSlope m)
    | .vertical _, .lineAtInfinity | .lineAtInfinity, .vertical _ => some .idealVertical
    | .lineAtInfinity, .lineAtInfinity => none

end Moulton

end Realizations
