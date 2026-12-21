module

public import Theory.Incidence
public import Theory.Hierarchy

public section

/-!
# Proofs.AffineDescent (Layer 3 — Purely Synthetic Playfair's Axiom & Parallelism)

Proves over ANY synthetic projective plane `hI : IsProjectivePlane I` and ANY distinguished
line at infinity `d : AffineDescent I` (pure Lean 4 `Init`, zero coordinates, zero
`Classical.choice`):
1. Parallelism is an equivalence relation (`parallel_refl`, `parallel_symm`, `parallel_trans`).
2. Distinct parallel affine lines share no affine point (`parallel_disjoint_or_eq`).
3. **Playfair's Axiom (`playfair_unique_parallel`):** Through any affine point `p` not on
   affine line `l`, there exists a unique affine line `m` parallel to `l`.
-/

namespace Proofs.AffineDescent

open Theory.Incidence
open Theory.Hierarchy

/-- Every affine line is parallel to itself (meets `H_∞` at a unique ideal point). -/
theorem parallel_refl {I : IncidenceStructure} (hI : IsProjectivePlane I)
    (d : AffineDescent I) (l : d.AffineLine) : d.parallel l l := by
  rcases hI.unique_meet l.val d.idealLine l.property with ⟨q, ⟨hql, hqInf⟩, _⟩
  exact ⟨q, hqInf, hql, hql⟩

/-- Parallelism is symmetric. -/
theorem parallel_symm {I : IncidenceStructure} (d : AffineDescent I)
    {l₁ l₂ : d.AffineLine} (h : d.parallel l₁ l₂) : d.parallel l₂ l₁ := by
  rcases h with ⟨q, hInf, h1, h2⟩
  exact ⟨q, hInf, h2, h1⟩

/-- Parallelism is transitive: two lines parallel to a third share its unique ideal point on `H_∞`. -/
theorem parallel_trans {I : IncidenceStructure} (hI : IsProjectivePlane I)
    (d : AffineDescent I) {l₁ l₂ l₃ : d.AffineLine}
    (h12 : d.parallel l₁ l₂) (h23 : d.parallel l₂ l₃) : d.parallel l₁ l₃ := by
  rcases h12 with ⟨q₁, hInf₁, h1, h2a⟩
  rcases h23 with ⟨q₂, hInf₂, h2b, h3⟩
  rcases hI.unique_meet l₂.val d.idealLine l₂.property with ⟨_, _, hUniq⟩
  have hEq : q₁ = q₂ := (hUniq q₁ ⟨h2a, hInf₁⟩).trans (hUniq q₂ ⟨h2b, hInf₂⟩).symm
  exact ⟨q₁, hInf₁, h1, hEq ▸ h3⟩

/-- Two parallel affine lines sharing an ordinary affine point must be identical. -/
theorem parallel_disjoint_or_eq {I : IncidenceStructure} (hI : IsProjectivePlane I)
    (d : AffineDescent I) {l₁ l₂ : d.AffineLine} (hPar : d.parallel l₁ l₂)
    (p : d.AffinePoint) (hp1 : d.affineIncident p l₁) (hp2 : d.affineIncident p l₂) :
    l₁ = l₂ := by
  rcases hPar with ⟨q, hqInf, hql1, hql2⟩
  have hpq : p.val ≠ q := fun h => p.property (h ▸ hqInf)
  rcases hI.unique_join p.val q hpq with ⟨l₀, _, hUniq⟩
  have h1 : l₁.val = l₀ := hUniq l₁.val ⟨hp1, hql1⟩
  have h2 : l₂.val = l₀ := hUniq l₂.val ⟨hp2, hql2⟩
  exact Subtype.ext (h1.trans h2.symm)

/-- **Synthetic Playfair's Parallel Postulate:**
    Through any affine point `p` not incident with affine line `l`, there exists a
    unique affine line `m` through `p` parallel to `l`. -/
theorem playfair_unique_parallel {I : IncidenceStructure} (hI : IsProjectivePlane I)
    (d : AffineDescent I) (l : d.AffineLine) (p : d.AffinePoint)
    (_hNot : ¬ d.affineIncident p l) :
    ExistsUnique (fun m : d.AffineLine => d.affineIncident p m ∧ d.parallel l m) := by
  rcases hI.unique_meet l.val d.idealLine l.property with ⟨q, ⟨hql, hqInf⟩, hMeetUniq⟩
  have hpq : p.val ≠ q := fun h => p.property (h ▸ hqInf)
  rcases hI.unique_join p.val q hpq with ⟨m₀, ⟨hpm₀, hqm₀⟩, hJoinUniq⟩
  have hm₀Ne : m₀ ≠ d.idealLine := fun h => p.property (h ▸ hpm₀)
  let m : d.AffineLine := ⟨m₀, hm₀Ne⟩
  refine ⟨m, ⟨hpm₀, ⟨q, hqInf, hql, hqm₀⟩⟩, fun m' ⟨hpm', ⟨q', hq'Inf, hq'l, hq'm'⟩⟩ => ?_⟩
  have hq'Eq : q' = q := hMeetUniq q' ⟨hq'l, hq'Inf⟩
  have hm'Eq : m'.val = m₀ := hJoinUniq m'.val ⟨hpm', hq'Eq ▸ hq'm'⟩
  exact Subtype.ext hm'Eq

end Proofs.AffineDescent
