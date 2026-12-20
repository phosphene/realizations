import Theory.Hierarchy
import Proofs.F2ProjectivePlane
import Proofs.AffineDescent

/-!
# Proofs.F2AffineDescent (Layer 3 — Certified `DESCENT-001` Witness in ℙ²(𝔽₂))

Instantiates `Theory.Hierarchy.AffineDescent` on the certified Fano plane `HomogeneousPoint F2`
with distinguished line at infinity `H_∞ = [0:0:1]`, applies synthetic Playfair's axiom
and `parallel_disjoint_or_eq`, and formally promotes Ledger card `DESCENT-001` to `proved`.
-/

namespace Proofs.F2AffineDescent

open Realizations
open Theory.Incidence
open Theory.Hierarchy
open Proofs.Canonical
open Proofs.F2ProjectivePlane

/-- Line at infinity `H_∞ = [0:0:1]` (`z = 0`) in ℙ²(𝔽₂). -/
def f2IdealLine : HomogeneousLine F2 := ⟨⟨0, 0, 1⟩, by decide⟩

/-- Certified affine descent `A²(𝔽₂) = ℙ²(𝔽₂) \ H_∞`. -/
def f2AffineDescent : AffineDescent (HomogeneousPoint F2) (HomogeneousLine F2) :=
  { idealLine := f2IdealLine }

/-- Ordinary affine line `l₁ = [0:1:0]` (`y = 0`). -/
def f2AffL1 : f2AffineDescent.AffineLine :=
  ⟨⟨⟨0, 1, 0⟩, by decide⟩, by decide⟩

/-- Ordinary affine line `l₂ = [0:1:1]` (`y + z = 0`, i.e., `Y = 1`). -/
def f2AffL2 : f2AffineDescent.AffineLine :=
  ⟨⟨⟨0, 1, 1⟩, by decide⟩, by decide⟩

/-- Ideal point `I₁ = [1:0:0]` on `H_∞` (horizontal direction). -/
def f2IdealI1 : HomogeneousPoint F2 := ⟨⟨1, 0, 0⟩, by decide⟩

/-- **Ledger Promotion Theorem (`DESCENT-001`):**
    In `A²(𝔽₂)`, lines `y = 0` (`[0:1:0]`) and `y + z = 0` (`[0:1:1]`) are distinct,
    parallel via their ideal intersection `I₁ = [1:0:0] ∈ H_∞`, and share no ordinary affine point. -/
theorem f2_affine_parallel_witness :
    f2AffL1 ≠ f2AffL2 ∧
    f2AffineDescent.parallel f2AffL1 f2AffL2 ∧
    (∀ p : f2AffineDescent.AffinePoint,
      ¬ (f2AffineDescent.affineIncident p f2AffL1 ∧ f2AffineDescent.affineIncident p f2AffL2)) := by
  have hNe : f2AffL1 ≠ f2AffL2 := fun h => by
    have hVal : f2AffL1.val = f2AffL2.val := congrArg Subtype.val h
    exact absurd hVal (by decide)
  have hPar : f2AffineDescent.parallel f2AffL1 f2AffL2 :=
    ⟨f2IdealI1,
     (f2_bilinear_incidence f2IdealI1 f2AffineDescent.idealLine).mpr (by decide),
     (f2_bilinear_incidence f2IdealI1 f2AffL1.val).mpr (by decide),
     (f2_bilinear_incidence f2IdealI1 f2AffL2.val).mpr (by decide)⟩
  refine ⟨hNe, hPar, fun p ⟨hp1, hp2⟩ => ?_⟩
  exact hNe (Proofs.AffineDescent.parallel_disjoint_or_eq f2AffineDescent hPar p hp1 hp2)

end Proofs.F2AffineDescent
