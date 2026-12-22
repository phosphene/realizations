module

public import Theory.Incidence
public import Theory.Polarity

public section

/-!
# Proofs.Polarity (Layer 3 — Purely Synthetic Collineation & Von Staudt Conic Theorems)

Purely synthetic, coordinate-free, strictly constructive (`0 Classical.choice`) theorems
in Lean 4 `Init` over arbitrary bundled `IncidenceStructure`s:
1. `Collineation.isProjectivePlane`: `IsProjectivePlane` is invariant under collineations.
2. `Polarity.conjugatePoints_symm` & `Polarity.conjugateLines_symm`: La Hire symmetry.
3. `Polarity.polar_absolute_disjoint` & `Polarity.isAbsoluteLine_isTangentLine`:
   in ANY projective plane with ANY polarity, every absolute line (the polar of an
   absolute point) is a synthetic tangent meeting the von Staudt conic at no other point.
4. `Polarity.polar_eq_join_of_conjugate`: the polar of a point conjugate to two distinct
   points `b ≠ c` is their unique joining line.
-/

namespace Proofs.Polarity

open Theory.Incidence
open Theory.Polarity

/-- `IsProjectivePlane` is invariant under any incidence collineation `f : Collineation I J`. -/
theorem collineation_isProjectivePlane {I J : IncidenceStructure}
    (f : Collineation I J) (hI : IsProjectivePlane I) : IsProjectivePlane J where
  unique_join p₁ p₂ hne := by
    have hInvNe : f.invPoint p₁ ≠ f.invPoint p₂ := fun h =>
      hne ((f.right_inv_point p₁).symm.trans ((congrArg f.toPoint h).trans (f.right_inv_point p₂)))
    rcases hI.unique_join (f.invPoint p₁) (f.invPoint p₂) hInvNe with ⟨l₀, ⟨h1, h2⟩, hUniq⟩
    have hMap : ∀ p l, I.incident (f.invPoint p) l ↔ J.incident p (f.toLine l) := fun p l => by
      have h := f.map_incident_iff (f.invPoint p) l
      rw [f.right_inv_point p] at h
      exact h.symm
    refine ⟨f.toLine l₀, ⟨(hMap p₁ l₀).mp h1, (hMap p₂ l₀).mp h2⟩, fun l ⟨hl1, hl2⟩ => ?_⟩
    have hInv1 : I.incident (f.invPoint p₁) (f.invLine l) :=
      (f.map_incident_iff _ _).mp (by rwa [f.right_inv_point, f.right_inv_line])
    have hInv2 : I.incident (f.invPoint p₂) (f.invLine l) :=
      (f.map_incident_iff _ _).mp (by rwa [f.right_inv_point, f.right_inv_line])
    exact (f.right_inv_line l).symm.trans (congrArg f.toLine (hUniq (f.invLine l) ⟨hInv1, hInv2⟩))
  unique_meet l₁ l₂ hne := by
    have hInvNe : f.invLine l₁ ≠ f.invLine l₂ := fun h =>
      hne ((f.right_inv_line l₁).symm.trans ((congrArg f.toLine h).trans (f.right_inv_line l₂)))
    rcases hI.unique_meet (f.invLine l₁) (f.invLine l₂) hInvNe with ⟨p₀, ⟨h1, h2⟩, hUniq⟩
    have hMap : ∀ p l, I.incident p (f.invLine l) ↔ J.incident (f.toPoint p) l := fun p l => by
      have h := f.map_incident_iff p (f.invLine l)
      rw [f.right_inv_line l] at h
      exact h.symm
    refine ⟨f.toPoint p₀, ⟨(hMap p₀ l₁).mp h1, (hMap p₀ l₂).mp h2⟩, fun p ⟨hp1, hp2⟩ => ?_⟩
    have hInv1 : I.incident (f.invPoint p) (f.invLine l₁) :=
      (f.map_incident_iff _ _).mp (by rwa [f.right_inv_point, f.right_inv_line])
    have hInv2 : I.incident (f.invPoint p) (f.invLine l₂) :=
      (f.map_incident_iff _ _).mp (by rwa [f.right_inv_point, f.right_inv_line])
    exact (f.right_inv_point p).symm.trans (congrArg f.toPoint (hUniq (f.invPoint p) ⟨hInv1, hInv2⟩))
  non_degenerate_quadrangle := by
    rcases hI.non_degenerate_quadrangle with
      ⟨p₁, p₂, p₃, p₄, h12, h13, h14, h23, h24, h34, hc123, hc124, hc134, hc234⟩
    have injP : ∀ {a b}, a ≠ b → f.toPoint a ≠ f.toPoint b := fun hab h =>
      hab ((f.left_inv_point _).symm.trans ((congrArg f.invPoint h).trans (f.left_inv_point _)))
    have nc : ∀ {a b c}, ¬ I.collinear a b c → ¬ J.collinear (f.toPoint a) (f.toPoint b) (f.toPoint c) :=
      fun hnc ⟨l, ha, hb, hc⟩ => hnc ⟨f.invLine l,
        (f.map_incident_iff _ _).mp (by rwa [f.right_inv_line]),
        (f.map_incident_iff _ _).mp (by rwa [f.right_inv_line]),
        (f.map_incident_iff _ _).mp (by rwa [f.right_inv_line])⟩
    exact ⟨f.toPoint p₁, f.toPoint p₂, f.toPoint p₃, f.toPoint p₄,
      injP h12, injP h13, injP h14, injP h23, injP h24, injP h34,
      nc hc123, nc hc124, nc hc134, nc hc234⟩

/-- Point conjugacy under any polarity is symmetric. -/
theorem conjugatePoints_symm {I : IncidenceStructure} (π : Polarity I) {p q : I.Point} :
    π.conjugatePoints p q ↔ π.conjugatePoints q p :=
  π.reciprocity p q

/-- Line conjugacy under any polarity is symmetric. -/
theorem conjugateLines_symm {I : IncidenceStructure} (π : Polarity I) {l m : I.Line} :
    π.conjugateLines l m ↔ π.conjugateLines m l := by
  unfold Polarity.conjugateLines
  calc I.incident (π.pole l) m
      ↔ I.incident (π.pole l) (π.polar (π.pole m)) := by rw [π.polar_pole m]
    _ ↔ I.incident (π.pole m) (π.polar (π.pole l)) := π.reciprocity (π.pole l) (π.pole m)
    _ ↔ I.incident (π.pole m) l := by rw [π.polar_pole l]

/-- A line `l` is absolute iff its pole `π.pole l` is an absolute point. -/
theorem isAbsoluteLine_iff_pole_absolute {I : IncidenceStructure} (π : Polarity I) (l : I.Line) :
    π.isAbsoluteLine l ↔ π.isAbsolutePoint (π.pole l) := by
  unfold Polarity.isAbsoluteLine Polarity.isAbsolutePoint
  rw [π.polar_pole l]

/-- **Purely Synthetic Tangent Uniqueness (Von Staudt):**
    In ANY projective plane with ANY polarity `π`, the polar of an absolute point `p`
    contains NO other absolute point `q ≠ p`. -/
theorem polar_absolute_disjoint {I : IncidenceStructure} (hI : IsProjectivePlane I)
    (π : Polarity I) {p q : I.Point}
    (hp : π.isAbsolutePoint p) (hq : π.isAbsolutePoint q) (hqne : q ≠ p) :
    ¬ I.incident q (π.polar p) := fun hqp => by
  have hpq : I.incident p (π.polar q) := (π.reciprocity q p).mp hqp
  rcases hI.unique_join p q hqne.symm with ⟨_, _, hUniq⟩
  have hPol : π.polar p = π.polar q :=
    (hUniq (π.polar p) ⟨hp, hqp⟩).trans (hUniq (π.polar q) ⟨hpq, hq⟩).symm
  exact hqne ((π.pole_polar q).symm.trans ((congrArg π.pole hPol.symm).trans (π.pole_polar p)))

/-- Every absolute point's polar line is a synthetic tangent line to the von Staudt conic. -/
theorem polar_isTangentLine {I : IncidenceStructure} (hI : IsProjectivePlane I)
    (π : Polarity I) {p : I.Point} (hp : π.isAbsolutePoint p) :
    π.IsTangentLine (π.polar p) :=
  ⟨p, hp, hp, fun _ hq hqne => polar_absolute_disjoint hI π hp hq hqne⟩

/-- Every absolute line is a synthetic tangent line to the von Staudt conic (at its pole). -/
theorem isAbsoluteLine_isTangentLine {I : IncidenceStructure} (hI : IsProjectivePlane I)
    (π : Polarity I) {l : I.Line} (hl : π.isAbsoluteLine l) :
    π.IsTangentLine l := by
  have hp : π.isAbsolutePoint (π.pole l) := (isAbsoluteLine_iff_pole_absolute π l).mp hl
  have hT := polar_isTangentLine hI π hp
  rwa [π.polar_pole l] at hT

/-- If two distinct points `b ≠ c` are both conjugate to `a`, then `π.polar a` is their
    unique joining line (and `a` is the pole of that line). -/
theorem polar_eq_join_of_conjugate {I : IncidenceStructure} (hI : IsProjectivePlane I)
    (π : Polarity I) {a b c : I.Point} {l : I.Line}
    (hbc : b ≠ c) (hab : π.conjugatePoints a b) (hac : π.conjugatePoints a c)
    (hbl : I.incident b l) (hcl : I.incident c l) :
    l = π.polar a := by
  have hba : I.incident b (π.polar a) := (π.reciprocity a b).mp hab
  have hca : I.incident c (π.polar a) := (π.reciprocity a c).mp hac
  rcases hI.unique_join b c hbc with ⟨_, _, hUniq⟩
  exact (hUniq l ⟨hbl, hcl⟩).trans (hUniq (π.polar a) ⟨hba, hca⟩).symm

end Proofs.Polarity
