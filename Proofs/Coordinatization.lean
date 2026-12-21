import Theory.Pappus
import Proofs.F3ProjectivePlane
import Proofs.Projective.Desargues
import Proofs.Projective.Pappus

/-!
# Proofs.Coordinatization (Layer 3 — Certified `COORD-001` Pappus Witness in ℙ²(𝔽₃))

Proves a concrete certified Pappus hexagon configuration in `HomogeneousPoint F3` (carrier lines
`y = 0` and `x = 0`, three cross-intersections `P=[1:1:1]`, `Q=[1:1:2]`, `R=[1:1:0]`
collinear on the Pappus axis `x + 2y = 0`), formally promoting Ledger card `COORD-001` to `proved`.
-/

namespace Proofs.Coordinatization

open Realizations
open Theory.Incidence
open Theory.Pappus
open Proofs.Canonical
open Proofs.F3ProjectivePlane

private def lY0 : HomogeneousLine F3 := ⟨⟨0, 1, 0⟩, by decide⟩
private def lX0 : HomogeneousLine F3 := ⟨⟨1, 0, 0⟩, by decide⟩

private def pA1 : HomogeneousPoint F3 := ⟨⟨1, 0, 0⟩, by decide⟩
private def pA2 : HomogeneousPoint F3 := ⟨⟨1, 0, 1⟩, by decide⟩
private def pA3 : HomogeneousPoint F3 := ⟨⟨1, 0, 2⟩, by decide⟩

private def pB1 : HomogeneousPoint F3 := ⟨⟨0, 1, 0⟩, by decide⟩
private def pB2 : HomogeneousPoint F3 := ⟨⟨0, 1, 1⟩, by decide⟩
private def pB3 : HomogeneousPoint F3 := ⟨⟨0, 1, 2⟩, by decide⟩

private def pP  : HomogeneousPoint F3 := ⟨⟨1, 1, 1⟩, by decide⟩
private def pQ  : HomogeneousPoint F3 := ⟨⟨1, 1, 2⟩, by decide⟩
private def pR  : HomogeneousPoint F3 := ⟨⟨1, 1, 0⟩, by decide⟩

private def lA1B2 : HomogeneousLine F3 := ⟨⟨0, 1, 2⟩, by decide⟩
private def lA2B1 : HomogeneousLine F3 := ⟨⟨1, 0, 2⟩, by decide⟩
private def lA1B3 : HomogeneousLine F3 := ⟨⟨0, 1, 1⟩, by decide⟩
private def lA3B1 : HomogeneousLine F3 := ⟨⟨1, 0, 1⟩, by decide⟩
private def lA2B3 : HomogeneousLine F3 := ⟨⟨1, 2, 2⟩, by decide⟩
private def lA3B2 : HomogeneousLine F3 := ⟨⟨1, 2, 1⟩, by decide⟩
private def lAxis : HomogeneousLine F3 := ⟨⟨1, 2, 0⟩, by decide⟩

private theorem inc3 {p : HomogeneousPoint F3} {l : HomogeneousLine F3}
    (h : ProjectivePlane.incidentBool p.val l.val = true) :
    instProjectivePlaneF3.incident p l := h

private theorem notInc3 {p : HomogeneousPoint F3} {l : HomogeneousLine F3}
    (h : ProjectivePlane.incidentBool p.val l.val = false) :
    ¬ instProjectivePlaneF3.incident p l := fun hTrue => Bool.false_ne_true (h.symm.trans hTrue)

/-- **Ledger Promotion Theorem (`COORD-001`):**
    Certified Pappus hexagon in ℙ²(𝔽₃) whose three cross-meets `[1:1:1]`, `[1:1:2]`,
    and `[1:1:0]` are collinear on the Pappus line `x + 2y = 0` (`[1:2:0]`). -/
theorem pappus_f3_witness :
    @IsPappusConfig (HomogeneousPoint F3) (HomogeneousLine F3) _ lY0 lX0 pA1 pA2 pA3 pB1 pB2 pB3 ∧
    @IsPappusCrossTriple (HomogeneousPoint F3) (HomogeneousLine F3) _ pA1 pA2 pA3 pB1 pB2 pB3 pP pQ pR ∧
    @collinear (HomogeneousPoint F3) (HomogeneousLine F3) _ pP pQ pR := by
  refine ⟨?_, ?_, ⟨lAxis, inc3 (by decide), inc3 (by decide), inc3 (by decide)⟩⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      inc3 (by decide), inc3 (by decide), inc3 (by decide),
      notInc3 (by decide), notInc3 (by decide), notInc3 (by decide),
      inc3 (by decide), inc3 (by decide), inc3 (by decide),
      notInc3 (by decide), notInc3 (by decide), notInc3 (by decide)⟩
  · exact
      ⟨⟨lA1B2, lA2B1, by decide, inc3 (by decide), inc3 (by decide), inc3 (by decide),
        inc3 (by decide), inc3 (by decide), inc3 (by decide)⟩,
       ⟨lA1B3, lA3B1, by decide, inc3 (by decide), inc3 (by decide), inc3 (by decide),
        inc3 (by decide), inc3 (by decide), inc3 (by decide)⟩,
       ⟨lA2B3, lA3B2, by decide, inc3 (by decide), inc3 (by decide), inc3 (by decide),
        inc3 (by decide), inc3 (by decide), inc3 (by decide)⟩⟩

/-- Universal Desargues's Theorem on ℙ²(𝔽₃) (specialized from `desargues_of_field`). -/
theorem desargues_f3 : Theory.Desargues.DesarguesAxiom (HomogeneousPoint F3) (HomogeneousLine F3) :=
  Proofs.Projective.desargues_of_field

/-- Universal Desargues's Theorem on ℙ²(𝔽₅) (specialized from `desargues_of_field`). -/
theorem desargues_f5 : Theory.Desargues.DesarguesAxiom (HomogeneousPoint F5) (HomogeneousLine F5) :=
  Proofs.Projective.desargues_of_field

/-- Universal Pappus's Hexagon Theorem on ℙ²(𝔽₃) (upgrades `COORD-001` to universal). -/
theorem pappus_f3 : PappusAxiom (HomogeneousPoint F3) (HomogeneousLine F3) :=
  Proofs.Projective.pappus_of_field

/-- Universal Pappus's Hexagon Theorem on ℙ²(𝔽₅) (specialized from `pappus_of_field`). -/
theorem pappus_f5 : PappusAxiom (HomogeneousPoint F5) (HomogeneousLine F5) :=
  Proofs.Projective.pappus_of_field

end Proofs.Coordinatization
