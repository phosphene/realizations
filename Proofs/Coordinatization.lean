module

public import Theory.Desargues
public import Theory.Pappus
public import Realizations.FiniteFields.F3
public import Realizations.FiniteFields.F5
public import Proofs.Canonical
import Proofs.Algebra.FiniteFields
import Proofs.Projective.Desargues
import Proofs.Projective.Pappus

public section

/-!
# Proofs.Coordinatization (Layer 3 — Certified `COORD-001` Pappus Witness & Universal Desargues/Pappus)

Proves a concrete certified Pappus hexagon configuration in ℙ²(𝔽₃) (formally promoting Ledger
card `COORD-001` to `proved`) and specializes universal constructive `DesarguesAxiom` and
`PappusAxiom` to ℙ²(𝔽₃) and ℙ²(𝔽₅).
-/

namespace Proofs.Coordinatization

open Realizations
open Theory.Incidence
open Theory.Desargues
open Theory.Pappus
open Proofs.Canonical
open Proofs.Algebra.FiniteFields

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
    (homogeneousIncidence F3).incident p l := h

private theorem notInc3 {p : HomogeneousPoint F3} {l : HomogeneousLine F3}
    (h : ProjectivePlane.incidentBool p.val l.val = false) :
    ¬ (homogeneousIncidence F3).incident p l := fun hTrue => Bool.false_ne_true (h.symm.trans hTrue)

/-- **Ledger Promotion Theorem (`COORD-001`):**
    Certified Pappus hexagon in ℙ²(𝔽₃) whose three cross-meets `[1:1:1]`, `[1:1:2]`,
    and `[1:1:0]` are collinear on the Pappus line `x + 2y = 0` (`[1:2:0]`). -/
theorem pappus_f3_witness :
    ∃ (l m : HomogeneousLine F3) (a₁ a₂ a₃ b₁ b₂ b₃ p q r : HomogeneousPoint F3),
      IsPappusConfig (homogeneousIncidence F3) l m a₁ a₂ a₃ b₁ b₂ b₃ ∧
      IsPappusCrossTriple (homogeneousIncidence F3) a₁ a₂ a₃ b₁ b₂ b₃ p q r ∧
      (homogeneousIncidence F3).collinear p q r := by
  refine ⟨lY0, lX0, pA1, pA2, pA3, pB1, pB2, pB3, pP, pQ, pR,
    ?_, ?_, ⟨lAxis, inc3 (by decide), inc3 (by decide), inc3 (by decide)⟩⟩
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
theorem desargues_f3 : DesarguesAxiom (homogeneousIncidence F3) :=
  Proofs.Projective.desargues_of_field

/-- Universal Desargues's Theorem on ℙ²(𝔽₅) (specialized from `desargues_of_field`). -/
theorem desargues_f5 : DesarguesAxiom (homogeneousIncidence F5) :=
  Proofs.Projective.desargues_of_field

/-- Universal Pappus's Hexagon Theorem on ℙ²(𝔽₃) (upgrades `COORD-001` to universal). -/
theorem pappus_f3 : PappusAxiom (homogeneousIncidence F3) :=
  Proofs.Projective.pappus_of_field

/-- Universal Pappus's Hexagon Theorem on ℙ²(𝔽₅) (specialized from `pappus_of_field`). -/
theorem pappus_f5 : PappusAxiom (homogeneousIncidence F5) :=
  Proofs.Projective.pappus_of_field

end Proofs.Coordinatization
