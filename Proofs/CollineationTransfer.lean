module

public import Theory.Incidence
public import Theory.Configurations
public import Theory.Desargues
public import Theory.Pappus
public import Theory.Polarity

public section

/-!
# Proofs.CollineationTransfer (Layer 3 — Synthetic Projective Invariance under Collineations)

Purely synthetic, coordinate-free, strictly constructive (`0 Classical.choice`) transport
theorems proving that `FanoAxiom`, `DesarguesAxiom`, `PappusAxiom`, and von Staudt
`Polarity` / `IsOvalConic` are invariant under any incidence collineation `f : Collineation I J`.
-/

namespace Proofs.CollineationTransfer

open Theory.Incidence Theory.Configurations Theory.Desargues Theory.Pappus Theory.Polarity

private theorem invPoint_ne {I J : IncidenceStructure} (f : Collineation I J)
    {p q : J.Point} (h : p ≠ q) : f.invPoint p ≠ f.invPoint q := fun heq =>
  h ((f.right_inv_point p).symm.trans ((congrArg f.toPoint heq).trans (f.right_inv_point q)))

private theorem invLine_ne {I J : IncidenceStructure} (f : Collineation I J)
    {l m : J.Line} (h : l ≠ m) : f.invLine l ≠ f.invLine m := fun heq =>
  h ((f.right_inv_line l).symm.trans ((congrArg f.toLine heq).trans (f.right_inv_line m)))

private theorem toLine_ne {I J : IncidenceStructure} (f : Collineation I J)
    {l m : I.Line} (h : l ≠ m) : f.toLine l ≠ f.toLine m := fun heq =>
  h ((f.left_inv_line l).symm.trans ((congrArg f.invLine heq).trans (f.left_inv_line m)))

private theorem inv_incident_iff {I J : IncidenceStructure} (f : Collineation I J)
    (p : J.Point) (l : J.Line) : I.incident (f.invPoint p) (f.invLine l) ↔ J.incident p l := by
  have h := f.map_incident_iff (f.invPoint p) (f.invLine l)
  rw [f.right_inv_point p, f.right_inv_line l] at h; exact h.symm

private theorem inv_collinear_iff {I J : IncidenceStructure} (f : Collineation I J)
    {a b c : J.Point} :
    I.collinear (f.invPoint a) (f.invPoint b) (f.invPoint c) ↔ J.collinear a b c := by
  constructor
  · rintro ⟨l, ha, hb, hc⟩
    have hM : ∀ p, I.incident (f.invPoint p) l → J.incident p (f.toLine l) := fun p hp => by
      have h := (f.map_incident_iff (f.invPoint p) l).mpr hp; rwa [f.right_inv_point p] at h
    exact ⟨f.toLine l, hM a ha, hM b hb, hM c hc⟩
  · rintro ⟨l, ha, hb, hc⟩
    exact ⟨f.invLine l, (inv_incident_iff f a l).mpr ha,
      (inv_incident_iff f b l).mpr hb, (inv_incident_iff f c l).mpr hc⟩

/-- Fano's axiom is invariant under any collineation `f : Collineation I J`. -/
theorem collineation_fano {I J : IncidenceStructure}
    (f : Collineation I J) (hI : FanoAxiom I) : FanoAxiom J := by
  intro a b c d p q r hQ hD hCol
  rcases hQ with ⟨hab, hac, had, hbc, hbd, hcd, nc1, nc2, nc3, nc4⟩
  rcases hD with ⟨⟨ab, cd, habcd, ha1, hb1, hc1, hd1, hp1, hp2⟩,
                  ⟨ac, bd, hacbd, ha2, hc2, hb2, hd2, hq1, hq2⟩,
                  ⟨ad, bc, hadbc, ha3, hd3, hb3, hc3, hr1, hr2⟩⟩
  have hInv : ∀ x l, J.incident x l → I.incident (f.invPoint x) (f.invLine l) :=
    fun x l h => (inv_incident_iff f x l).mpr h
  exact hI _ _ _ _ _ _ _
    ⟨invPoint_ne f hab, invPoint_ne f hac, invPoint_ne f had, invPoint_ne f hbc,
     invPoint_ne f hbd, invPoint_ne f hcd, fun h => nc1 ((inv_collinear_iff f).mp h),
     fun h => nc2 ((inv_collinear_iff f).mp h), fun h => nc3 ((inv_collinear_iff f).mp h),
     fun h => nc4 ((inv_collinear_iff f).mp h)⟩
    ⟨⟨_, _, invLine_ne f habcd, hInv _ _ ha1, hInv _ _ hb1, hInv _ _ hc1, hInv _ _ hd1, hInv _ _ hp1, hInv _ _ hp2⟩,
     ⟨_, _, invLine_ne f hacbd, hInv _ _ ha2, hInv _ _ hc2, hInv _ _ hb2, hInv _ _ hd2, hInv _ _ hq1, hInv _ _ hq2⟩,
     ⟨_, _, invLine_ne f hadbc, hInv _ _ ha3, hInv _ _ hd3, hInv _ _ hb3, hInv _ _ hc3, hInv _ _ hr1, hInv _ _ hr2⟩⟩
    ((inv_collinear_iff f).mpr hCol)

/-- Desargues's axiom is invariant under any collineation `f : Collineation I J`. -/
theorem collineation_desargues {I J : IncidenceStructure}
    (f : Collineation I J) (hI : DesarguesAxiom I) : DesarguesAxiom J := by
  intro a₁ b₁ c₁ a₂ b₂ c₂ o hP
  rcases hP with ⟨⟨h1, h2, h3, nc1⟩, ⟨h4, h5, h6, nc2⟩, ha, hb, hc,
    ⟨la, lb, lc, hlab, hlac, hlbc, hoa, ha1, ha2, hob, hb1, hb2, hoc, hc1, hc2⟩⟩
  have hInv : ∀ x l, J.incident x l → I.incident (f.invPoint x) (f.invLine l) :=
    fun x l h => (inv_incident_iff f x l).mpr h
  have hMap : ∀ x l, I.incident (f.invPoint x) l → J.incident x (f.toLine l) := fun x l h => by
    have h' := (f.map_incident_iff (f.invPoint x) l).mpr h; rwa [f.right_inv_point x] at h'
  rcases hI (f.invPoint a₁) (f.invPoint b₁) (f.invPoint c₁)
    (f.invPoint a₂) (f.invPoint b₂) (f.invPoint c₂) (f.invPoint o)
    ⟨⟨invPoint_ne f h1, invPoint_ne f h2, invPoint_ne f h3, fun h => nc1 ((inv_collinear_iff f).mp h)⟩,
     ⟨invPoint_ne f h4, invPoint_ne f h5, invPoint_ne f h6, fun h => nc2 ((inv_collinear_iff f).mp h)⟩,
     invPoint_ne f ha, invPoint_ne f hb, invPoint_ne f hc,
     ⟨f.invLine la, f.invLine lb, f.invLine lc, invLine_ne f hlab, invLine_ne f hlac, invLine_ne f hlbc,
       hInv o la hoa, hInv a₁ la ha1, hInv a₂ la ha2, hInv o lb hob, hInv b₁ lb hb1, hInv b₂ lb hb2,
       hInv o lc hoc, hInv c₁ lc hc1, hInv c₂ lc hc2⟩⟩ with
    ⟨p, q, r, ⟨l1, l2, hne1, hp1, hp2, hp3, hp4, hp5, hp6⟩,
      ⟨m1, m2, hne2, hq1, hq2, hq3, hq4, hq5, hq6⟩,
      ⟨n1, n2, hne3, hr1, hr2, hr3, hr4, hr5, hr6⟩, ⟨k, hpk, hqk, hrk⟩⟩
  refine ⟨f.toPoint p, f.toPoint q, f.toPoint r,
    ⟨f.toLine l1, f.toLine l2, toLine_ne f hne1, hMap a₁ l1 hp1, hMap b₁ l1 hp2, hMap a₂ l2 hp3,
      hMap b₂ l2 hp4, (f.map_incident_iff p l1).mpr hp5, (f.map_incident_iff p l2).mpr hp6⟩,
    ⟨f.toLine m1, f.toLine m2, toLine_ne f hne2, hMap b₁ m1 hq1, hMap c₁ m1 hq2, hMap b₂ m2 hq3,
      hMap c₂ m2 hq4, (f.map_incident_iff q m1).mpr hq5, (f.map_incident_iff q m2).mpr hq6⟩,
    ⟨f.toLine n1, f.toLine n2, toLine_ne f hne3, hMap c₁ n1 hr1, hMap a₁ n1 hr2, hMap c₂ n2 hr3,
      hMap a₂ n2 hr4, (f.map_incident_iff r n1).mpr hr5, (f.map_incident_iff r n2).mpr hr6⟩,
    ⟨f.toLine k, (f.map_incident_iff p k).mpr hpk, (f.map_incident_iff q k).mpr hqk,
      (f.map_incident_iff r k).mpr hrk⟩⟩

/-- Pappus's hexagon axiom is invariant under any collineation `f : Collineation I J`. -/
theorem collineation_pappus {I J : IncidenceStructure}
    (f : Collineation I J) (hI : PappusAxiom I) : PappusAxiom J := by
  intro l m a₁ a₂ a₃ b₁ b₂ b₃ p q r hCfg hCross
  rcases hCfg with ⟨hlm, ha12, ha13, ha23, hb12, hb13, hb23,
    ha1l, ha2l, ha3l, ha1nm, ha2nm, ha3nm, hb1m, hb2m, hb3m, hb1nl, hb2nl, hb3nl⟩
  rcases hCross with ⟨⟨u1, v1, huv1, h1, h2, h3, h4, h5, h6⟩,
                      ⟨u2, v2, huv2, g1, g2, g3, g4, g5, g6⟩,
                      ⟨u3, v3, huv3, k1, k2, k3, k4, k5, k6⟩⟩
  have hInv : ∀ x k, J.incident x k ↔ I.incident (f.invPoint x) (f.invLine k) :=
    fun x k => (inv_incident_iff f x k).symm
  exact (inv_collinear_iff f).mp <| hI _ _ _ _ _ _ _ _ _ _ _
    ⟨invLine_ne f hlm, invPoint_ne f ha12, invPoint_ne f ha13, invPoint_ne f ha23,
     invPoint_ne f hb12, invPoint_ne f hb13, invPoint_ne f hb23,
     (hInv a₁ l).mp ha1l, (hInv a₂ l).mp ha2l, (hInv a₃ l).mp ha3l,
     fun h => ha1nm ((hInv a₁ m).mpr h), fun h => ha2nm ((hInv a₂ m).mpr h), fun h => ha3nm ((hInv a₃ m).mpr h),
     (hInv b₁ m).mp hb1m, (hInv b₂ m).mp hb2m, (hInv b₃ m).mp hb3m,
     fun h => hb1nl ((hInv b₁ l).mpr h), fun h => hb2nl ((hInv b₂ l).mpr h), fun h => hb3nl ((hInv b₃ l).mpr h)⟩
    ⟨⟨_, _, invLine_ne f huv1, (hInv _ _).mp h1, (hInv _ _).mp h2, (hInv _ _).mp h3, (hInv _ _).mp h4, (hInv _ _).mp h5, (hInv _ _).mp h6⟩,
     ⟨_, _, invLine_ne f huv2, (hInv _ _).mp g1, (hInv _ _).mp g2, (hInv _ _).mp g3, (hInv _ _).mp g4, (hInv _ _).mp g5, (hInv _ _).mp g6⟩,
     ⟨_, _, invLine_ne f huv3, (hInv _ _).mp k1, (hInv _ _).mp k2, (hInv _ _).mp k3, (hInv _ _).mp k4, (hInv _ _).mp k5, (hInv _ _).mp k6⟩⟩

/-- Conjugation of any polarity `π : Polarity I` along a collineation `f : Collineation I J`. -/
def collineation_polarity {I J : IncidenceStructure}
    (f : Collineation I J) (π : Polarity I) : Polarity J where
  polar p := f.toLine (π.polar (f.invPoint p))
  pole l := f.toPoint (π.pole (f.invLine l))
  pole_polar p := by rw [f.left_inv_line, π.pole_polar, f.right_inv_point]
  polar_pole l := by rw [f.left_inv_point, π.polar_pole, f.right_inv_line]
  reciprocity p q := by
    have h1 := f.map_incident_iff (f.invPoint p) (π.polar (f.invPoint q))
    have h2 := f.map_incident_iff (f.invPoint q) (π.polar (f.invPoint p))
    rw [f.right_inv_point p] at h1; rw [f.right_inv_point q] at h2
    exact h1.trans ((π.reciprocity (f.invPoint p) (f.invPoint q)).trans h2.symm)

theorem collineation_polarity_isAbsolutePoint_iff {I J : IncidenceStructure}
    (f : Collineation I J) (π : Polarity I) (p : J.Point) :
    (collineation_polarity f π).isAbsolutePoint p ↔ π.isAbsolutePoint (f.invPoint p) := by
  have h := f.map_incident_iff (f.invPoint p) (π.polar (f.invPoint p))
  rwa [f.right_inv_point p] at h

/-- `Polarity.IsOvalConic` is invariant under conjugation by any collineation. -/
theorem collineation_isOvalConic {I J : IncidenceStructure}
    (f : Collineation I J) (π : Polarity I) (hOval : π.IsOvalConic) :
    (collineation_polarity f π).IsOvalConic := by
  intro a b c hab hac hbc ha hb hc hCol
  exact hOval (f.invPoint a) (f.invPoint b) (f.invPoint c)
    (invPoint_ne f hab) (invPoint_ne f hac) (invPoint_ne f hbc)
    ((collineation_polarity_isAbsolutePoint_iff f π a).mp ha)
    ((collineation_polarity_isAbsolutePoint_iff f π b).mp hb)
    ((collineation_polarity_isAbsolutePoint_iff f π c).mp hc)
    ((inv_collinear_iff f).mpr hCol)

end Proofs.CollineationTransfer
