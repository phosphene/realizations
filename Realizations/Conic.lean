module

public import Realizations.FiniteFields.F5
public import Realizations.ProjectivePlane
public import Realizations.FinitePlane
public import Realizations.AffineChart

@[expose] public section

/-!
# Realizations.Conic (Layer 1c — Proof-Free Homogeneous Unit Conic & Circular Points)

Pure-`Init`, 0-proof, `0 noncomputable` homogeneous representation of the unit conic
`C : x² + y² - z² = 0` over any `ComputableField F` (Semple & Kneebone Chapter I).
Over `F5`, since `2² = 4 = -1 (mod 5)`, the conic intersects the line at infinity
`H_∞ : z = 0` at the two finite-field circular points `[1:2:0]` and `[1:3:0]`.
-/

namespace Realizations.Conic

open Realizations
open Realizations.ProjectivePlane
open Realizations.AffineChart

variable {F : Type} [ComputableField F]

/-- Homogeneous quadratic form for the unit conic `x² + y² - z² = 0`. -/
def unitConicBool (p : PointCoordinates F) : Bool :=
  (p.x * p.x + p.y * p.y - p.z * p.z) == 0

/-- All canonical points on the unit conic `x² + y² - z² = 0` in `P²(F)`. -/
def unitConicPoints (F : Type) [FiniteComputableField F] : List (PointCoordinates F) :=
  (allPoints F).filter unitConicBool

/-- Polar / tangent line `x₀·x + y₀·y - z₀·z = 0` of the unit conic at point `p = [x₀:y₀:z₀]`. -/
def tangentLineAt (p : PointCoordinates F) : LineCoordinates F :=
  ⟨p.x, p.y, -p.z⟩

/-- Canonical polar line map `[x:y:z] ↦ [x:y:-z]` (fixing `[0:0:1] ↦ [0:0:1]`) for the unit conic. -/
def unitPolarLine (p : PointCoordinates F) : LineCoordinates F :=
  if p.x == 0 && p.y == 0 then ⟨0, 0, 1⟩ else ⟨p.x, p.y, -p.z⟩

/-- Canonical pole point map `[a:b:c] ↦ [a:b:-c]` (fixing `[0:0:1] ↦ [0:0:1]`) for the unit conic. -/
def unitPolePoint (l : LineCoordinates F) : PointCoordinates F :=
  if l.a == 0 && l.b == 0 then ⟨0, 0, 1⟩ else ⟨l.a, l.b, -l.c⟩

/-- All canonical points on the unit conic that lie on the line at infinity `H_∞ : z = 0`. -/
def idealConicPoints (F : Type) [FiniteComputableField F] : List (PointCoordinates F) :=
  (unitConicPoints F).filter isAtInfinity

/-- First circular point at infinity `I = [1:2:0]` on `x² + y² - z² = 0` in `P²(F5)`. -/
def circularPointPosF5 : PointCoordinates F5 := ⟨1, 2, 0⟩

/-- Second circular point at infinity `J = [1:3:0]` on `x² + y² - z² = 0` in `P²(F5)`. -/
def circularPointNegF5 : PointCoordinates F5 := ⟨1, 3, 0⟩

end Realizations.Conic
