module

public import Realizations.FiniteFields.Class
public import Realizations.ProjectivePlane

@[expose] public section

/-!
# Realizations.FinitePlane

Finite Bruhat/Schubert enumeration (`allPoints`, `allLines`) for projective planes over
a `FiniteComputableField F`, decoupled from general `Realizations.ProjectivePlane`.
-/

namespace Realizations.ProjectivePlane

/-- Exhaustive duplicate-free list of all `q² + q + 1` canonical homogeneous points in P²(F)
    via the Bruhat/Schubert cell decomposition `[0:0:1] ⊔ [0:1:z] ⊔ [1:y:z]`. -/
def allPoints (F : Type) [FiniteComputableField F] : List (PointCoordinates F) :=
  let elts := FiniteComputableField.all (F := F)
  PointCoordinates.mk 0 0 1 ::
    (elts.map fun z => PointCoordinates.mk 0 1 z) ++
    (elts.flatMap fun y => elts.map fun z => PointCoordinates.mk 1 y z)

/-- Exhaustive list of all canonical homogeneous lines in P²(F). -/
def allLines (F : Type) [FiniteComputableField F] : List (LineCoordinates F) :=
  (allPoints F).map fun p => LineCoordinates.mk p.x p.y p.z

end Realizations.ProjectivePlane
