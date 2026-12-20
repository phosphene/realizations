import Proofs.F3Det3
/-! # Proofs.F3Collinear (Layer 3 — Collinearity ↔ `det3 = 0` & Canonical Scaling over 𝔽₃) -/
namespace Proofs.F3Collinear

open Realizations Realizations.ProjectivePlane Theory.Incidence
open Proofs.Canonical Proofs.F3Field Proofs.F3ProjectivePlane Proofs.F3Det3

private theorem det3_span2 (e₁ e₂ : PointCoordinates F3) (a₁ b₁ a₂ b₂ a₃ b₃ : F3) :
    det3 (add3 (smul3 a₁ e₁) (smul3 b₁ e₂))
         (add3 (smul3 a₂ e₁) (smul3 b₂ e₂))
         (add3 (smul3 a₃ e₁) (smul3 b₃ e₂)) = 0 := by
  simp only [det3_add3_1, det3_add3_2, det3_add3_3, det3_smul3_1, det3_smul3_2, det3_smul3_3,
    det3_self12, det3_self23, det3_self13, f3_mul_zero, f3_add_zero]

theorem det3_zero_of_collinear {u v w : PointCoordinates F3} {l : HomogeneousLine F3}
    (hu : dot3 u l.val = 0) (hv : dot3 v l.val = 0) (hw : dot3 w l.val = 0) :
    det3 u v w = 0 := by
  rcases l with ⟨⟨a, b, c⟩, hl⟩
  cases a with
  | one =>
    let e₁ : PointCoordinates F3 := ⟨-b, 1, 0⟩; let e₂ : PointCoordinates F3 := ⟨-c, 0, 1⟩
    have rep : ∀ p : PointCoordinates F3, dot3 p ⟨1, b, c⟩ = 0 → p = add3 (smul3 p.y e₁) (smul3 p.z e₂) := by
      intro ⟨x, y, z⟩ hp; unfold dot3 at hp; rw [f3_one_mul] at hp
      have hx := f3_solve_add_zero hp; rw [f3_neg_add] at hx; unfold add3 smul3 e₁ e₂
      simp only [f3_mul_one, f3_mul_zero, f3_add_zero, f3_zero_add, f3_mul_neg, f3_mul_comm y b, f3_mul_comm z c]
      exact congrArg (PointCoordinates.mk · y z) hx
    rw [rep u hu, rep v hv, rep w hw]; exact det3_span2 e₁ e₂ _ _ _ _ _ _
  | two => simp [isCanonicalLine] at hl
  | zero =>
    cases b with
    | one =>
      let e₁ : PointCoordinates F3 := ⟨1, 0, 0⟩; let e₂ : PointCoordinates F3 := ⟨0, -c, 1⟩
      have rep : ∀ p : PointCoordinates F3, dot3 p ⟨0, 1, c⟩ = 0 → p = add3 (smul3 p.x e₁) (smul3 p.z e₂) := by
        intro ⟨x, y, z⟩ hp; unfold dot3 at hp; rw [f3_zero_mul, f3_zero_add, f3_one_mul] at hp
        have hy : y = -(c * z) := by cases y <;> cases c <;> cases z <;> first | rfl | cases hp
        unfold add3 smul3 e₁ e₂
        simp only [f3_mul_one, f3_mul_zero, f3_add_zero, f3_zero_add, f3_mul_neg, f3_mul_comm z c]
        exact congrArg (PointCoordinates.mk x · z) hy
      rw [rep u hu, rep v hv, rep w hw]; exact det3_span2 e₁ e₂ _ _ _ _ _ _
    | two => simp [isCanonicalLine] at hl
    | zero =>
      cases c with
      | one =>
        let e₁ : PointCoordinates F3 := ⟨1, 0, 0⟩; let e₂ : PointCoordinates F3 := ⟨0, 1, 0⟩
        have rep : ∀ p : PointCoordinates F3, dot3 p ⟨0, 0, 1⟩ = 0 → p = add3 (smul3 p.x e₁) (smul3 p.y e₂) := by
          intro ⟨x, y, z⟩ hp; unfold dot3 at hp
          rw [f3_zero_mul, f3_zero_mul, f3_add_zero, f3_zero_add, f3_one_mul] at hp
          unfold add3 smul3 e₁ e₂; simp only [f3_mul_one, f3_mul_zero, f3_add_zero, f3_zero_add]
          exact congrArg (PointCoordinates.mk x y ·) hp
        rw [rep u hu, rep v hv, rep w hw]; exact det3_span2 e₁ e₂ _ _ _ _ _ _
      | zero | two => simp [isCanonicalLine] at hl

theorem exists_canonical_of_ne_zero {v : PointCoordinates F3} (hv : v ≠ ⟨0, 0, 0⟩) :
    ∃ (p : HomogeneousPoint F3) (s : F3), s ≠ 0 ∧ v = smul3 s p.val := by
  rcases v with ⟨x, y, z⟩
  cases x with
  | one  => exact ⟨⟨⟨1, y, z⟩, by simp [isCanonicalPoint]⟩, 1, by decide, by
      unfold smul3; rw [f3_one_mul, f3_one_mul, f3_one_mul]; rfl⟩
  | two  => exact ⟨⟨⟨1, 2 * y, 2 * z⟩, by simp [isCanonicalPoint]⟩, 2, by decide, by
      unfold smul3; rw [f3_mul_one, ← f3_mul_assoc, ← f3_mul_assoc]
      change PointCoordinates.mk 2 y z = PointCoordinates.mk 2 (1 * y) (1 * z); rw [f3_one_mul, f3_one_mul]⟩
  | zero => cases y with
    | one  => exact ⟨⟨⟨0, 1, z⟩, by simp [isCanonicalPoint]⟩, 1, by decide, by
        unfold smul3; rw [f3_one_mul, f3_one_mul, f3_one_mul]; rfl⟩
    | two  => exact ⟨⟨⟨0, 1, 2 * z⟩, by simp [isCanonicalPoint]⟩, 2, by decide, by
        unfold smul3; rw [f3_mul_zero, f3_mul_one, ← f3_mul_assoc]
        change PointCoordinates.mk 0 2 z = PointCoordinates.mk 0 2 (1 * z); rw [f3_one_mul]⟩
    | zero => cases z with
      | zero => exact absurd rfl hv
      | one  => exact ⟨⟨⟨0, 0, 1⟩, by decide⟩, 1, by decide, by decide⟩
      | two  => exact ⟨⟨⟨0, 0, 1⟩, by decide⟩, 2, by decide, by decide⟩

private def checkJoinNonZero : Bool :=
  f3ProjPoints.all fun a => f3ProjPoints.all fun b =>
    if a == b then true else
      let l := join a.val b.val; !(l.a == 0 && l.b == 0 && l.c == 0)

theorem det3_ne_zero_of_not_collinear {a b c : HomogeneousPoint F3} (hab : a ≠ b)
    (hNot : ¬ @collinear (HomogeneousPoint F3) (HomogeneousLine F3) _ a b c) : det3 a.val b.val c.val ≠ 0 := by
  intro hZero
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (by decide : checkJoinNonZero = true)
    a (mem_f3ProjPoints a)) b (mem_f3ProjPoints b)
  rw [beq_false_of_ne hab] at h1
  have hne : (⟨(join a.val b.val).a, (join a.val b.val).b, (join a.val b.val).c⟩ : PointCoordinates F3) ≠ ⟨0, 0, 0⟩ :=
    fun h => by rcases PointCoordinates.mk.inj h with ⟨ha0, hb0, hc0⟩; simp [ha0, hb0, hc0] at h1
  rcases exists_canonical_of_ne_zero hne with ⟨lp, s, hs, hEq⟩
  let l : HomogeneousLine F3 := ⟨⟨lp.val.x, lp.val.y, lp.val.z⟩, lp.property⟩
  have hScale : ∀ p : PointCoordinates F3, dot3 p (join a.val b.val) = s * dot3 p l.val := fun p => by
    have ha : (join a.val b.val).a = s * lp.val.x := congrArg PointCoordinates.x hEq
    have hb : (join a.val b.val).b = s * lp.val.y := congrArg PointCoordinates.y hEq
    have hc : (join a.val b.val).c = s * lp.val.z := congrArg PointCoordinates.z hEq
    unfold dot3; rw [ha, hb, hc, f3_left_distrib, f3_left_distrib, f3_mul_assoc, f3_mul_assoc, f3_mul_assoc]
  have hToInc : ∀ p : PointCoordinates F3, dot3 p (join a.val b.val) = 0 → incidentBool p l.val = true := fun p hp =>
    beq_iff_eq.mpr ((f3_mul_eq_zero (show s * dot3 p l.val = 0 by rw [← hScale p]; exact hp)).resolve_left hs)
  exact hNot ⟨l, hToInc a.val (det3_self13 a.val b.val), hToInc b.val (det3_self23 b.val a.val), hToInc c.val hZero⟩
end Proofs.F3Collinear
