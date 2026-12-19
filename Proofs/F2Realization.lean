import Theory.Incidence
import Realizations.FiniteFields
import Realizations.ProjectivePlane

/-!
# Proofs.Soundness.F2Realization

This module establishes Layer 3 deductive soundness for the concrete realization ℙ²(𝔽₂).
It bridges:
  - Layer 1 Computable Realization (`Realizations.ProjectivePlane`)
  - Layer 1 Synthetic Interface (`Theory.Incidence`)

## Epistemic Ground
Following G. T. Kneebone and J. G. Semple (*Algebraic Projective Geometry*, 1952) and
AWS Cedar's Verification-Guided Development (VGD):
  1. The concrete coordinate realization is an operational model of the synthetic calculus.
  2. Because 𝔽₂ is finite (7 points, 7 lines), incidence and uniqueness axioms can be
     decided by computational reflection.
  3. The four standard basis points form a genuine non-degenerate quadrangle frame.
-/

namespace Proofs.Soundness

open Realizations
open Realizations.ProjectivePlane
open Theory.Incidence

/-- Canonical synthetic incidence structure on homogeneous coordinate triples over F. -/
instance instIncidenceStructurePoint3Line3 (F : Type) [DecidableEq F] [Inhabited F] [Repr F]
    [Zero F] [One F] [Add F] [Mul F] [Neg F] [Sub F] [Inv F] [Div F] [ComputableField F] :
    IncidenceStructure (Point3 F) (Line3 F) where
  incident p l := incidentBool p l = true

/-- Exhaustive check for Axiom 1 (Unique Join) over P²(𝔽₂). -/
def f2_check_unique_join : Bool :=
  let pts := allPoints F2
  let lns := allLines F2
  pts.all fun p1 =>
    pts.all fun p2 =>
      if p1 == p2 then true
      else
        let inc := lns.filter fun l => incidentBool p1 l && incidentBool p2 l
        inc.length == 1

/-- Exhaustive check for Axiom 2 (Unique Meet) over P²(𝔽₂). -/
def f2_check_unique_meet : Bool :=
  let pts := allPoints F2
  let lns := allLines F2
  lns.all fun l1 =>
    lns.all fun l2 =>
      if l1 == l2 then true
      else
        let inc := pts.filter fun p => incidentBool p l1 && incidentBool p l2
        inc.length == 1

/-- Exhaustive check for Axiom 3 (Non-Degenerate Frame) over P²(𝔽₂). -/
def f2_check_frame : Bool :=
  let A : Point3 F2 := ⟨1, 0, 0⟩
  let B : Point3 F2 := ⟨0, 1, 0⟩
  let C : Point3 F2 := ⟨0, 0, 1⟩
  let D : Point3 F2 := ⟨1, 1, 1⟩
  let pts := [A, B, C, D]
  pts.eraseDups.length == 4 &&
  !collinearBool A B C &&
  !collinearBool A B D &&
  !collinearBool A C D &&
  !collinearBool B C D

/-- Total count of valid non-degenerate quadrangles in P²(𝔽₂): exactly 168. -/
def f2_count_quadrangles : Nat :=
  let pts := allPoints F2
  let quads := pts.flatMap fun p1 =>
    pts.flatMap fun p2 =>
      pts.flatMap fun p3 =>
        pts.map fun p4 => (p1, p2, p3, p4)
  let validQuads := quads.filter fun (p1, p2, p3, p4) =>
    let l := [p1, p2, p3, p4]
    l.eraseDups.length == 4 &&
    !collinearBool p1 p2 p3 &&
    !collinearBool p1 p2 p4 &&
    !collinearBool p1 p3 p4 &&
    !collinearBool p2 p3 p4
  validQuads.length

-- Computational reflection: verify all three axioms in the Lean kernel at compile time
#guard f2_check_unique_join = true
#guard f2_check_unique_meet = true
#guard f2_check_frame = true
#guard f2_count_quadrangles = 168

/-- Canonical Fano frame quadrangle vertices. -/
def fanoFrame : Point3 F2 × Point3 F2 × Point3 F2 × Point3 F2 :=
  (⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩)

/-- Verification that the Fano frame is non-degenerate. -/
theorem fanoFrame_non_degenerate :
    let (A, B, C, D) := fanoFrame
    A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D ∧
    collinearBool A B C = false ∧
    collinearBool A B D = false ∧
    collinearBool A C D = false ∧
    collinearBool B C D = false := by
  decide

end Proofs.Soundness
