module

public import Theory.Incidence
public import Proofs.Moulton.Warp
import Proofs.Algebra.LawfulField
import Proofs.Algebra.FieldLemmas
import Proofs.Algebra.Rational
import Proofs.Moulton.JoinMeet

public section

/-!
# Proofs.Moulton.Plane (Layer 3 — Sub-Layer P3 Constructive `IsProjectivePlane` for ℳ(ℚ))

Proves constructively (`0 Classical.choice`, pure Lean 4 `Init`) that the projective
completion of the Rational Moulton Plane `moultonIncidenceQ` satisfies all three axioms
of `Theory.Incidence.IsProjectivePlane`.
-/

namespace Proofs.Moulton

open Realizations Theory.Incidence
open Proofs.Algebra Proofs.Algebra.LawfulField Proofs.Algebra.Rational Proofs.Algebra.RationalOrder

private theorem evalQ_sub_eq (m x y : ReducedRational) : evalQ m (y - evalQ m 0 x) x = y := by
  unfold evalQ; rw [LawfulField.add_zero, LawfulField.add_comm, sub_add_cancel_q]

private theorem b_eq_of_evalQ {m b x y : ReducedRational} (h : y = evalQ m b x) :
    b = y - evalQ m 0 x := by
  unfold evalQ at h ⊢
  rw [h, LawfulField.add_zero, LawfulField.add_comm _ b, LawfulField.sub_eq_add_neg,
      LawfulField.add_assoc, LawfulField.add_neg_cancel, LawfulField.add_zero]

private theorem unique_join_aff_ideal (x y m : ReducedRational) :
    ExistsUnique (fun l : MoultonLineQ => moultonIncQ (.affine x y) l ∧ moultonIncQ (.idealSlope m) l) := by
  refine ⟨.sloped m (y - evalQ m 0 x), ⟨(evalQ_sub_eq m x y).symm, rfl⟩, ?_⟩
  rintro (⟨_, _⟩ | _ | _) ⟨h1, h2⟩ <;> first | (cases h2; exact congrArg (MoultonLineQ.sloped m) (b_eq_of_evalQ h1)) | exact False.elim h2 | exact False.elim h1
private theorem unique_join_aff_vert (x y : ReducedRational) :
    ExistsUnique (fun l : MoultonLineQ => moultonIncQ (.affine x y) l ∧ moultonIncQ .idealVertical l) := by
  refine ⟨.vertical x, ⟨rfl, trivial⟩, ?_⟩
  rintro (⟨_, _⟩ | _ | _) ⟨h1, h2⟩ <;> first | exact False.elim h2 | exact congrArg MoultonLineQ.vertical h1.symm | exact False.elim h1

private theorem unique_join_aff_aff {x₁ y₁ x₂ y₂ : ReducedRational}
    (hne : MoultonPointQ.affine x₁ y₁ ≠ MoultonPointQ.affine x₂ y₂) :
    ExistsUnique (fun l : MoultonLineQ => moultonIncQ (.affine x₁ y₁) l ∧ moultonIncQ (.affine x₂ y₂) l) := by
  rcases ratLt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · obtain ⟨⟨m, b⟩, ⟨h1, h2⟩, hU⟩ := unique_join_affine_lt (y₁ := y₁) (y₂ := y₂) hlt
    refine ⟨.sloped m b, ⟨h1, h2⟩, ?_⟩
    rintro (⟨m', b'⟩ | _ | _) ⟨hl1, hl2⟩
    · have hEq := hU (m', b') ⟨hl1, hl2⟩; cases congrArg Prod.fst hEq; cases congrArg Prod.snd hEq; rfl
    · exact absurd (hl1.trans hl2.symm) (ratLt_ne hlt)
    · exact False.elim hl1
  · refine ⟨.vertical x₁, ⟨rfl, rfl⟩, ?_⟩
    rintro (⟨_, _⟩ | _ | _) ⟨hl1, hl2⟩ <;>
      first | exact absurd (congrArg (MoultonPointQ.affine x₁) (hl1.trans hl2.symm)) hne | exact congrArg MoultonLineQ.vertical hl1.symm | exact False.elim hl1
  · obtain ⟨⟨m, b⟩, ⟨h2, h1⟩, hU⟩ := unique_join_affine_lt (y₁ := y₂) (y₂ := y₁) hgt
    refine ⟨.sloped m b, ⟨h1, h2⟩, ?_⟩
    rintro (⟨m', b'⟩ | _ | _) ⟨hl1, hl2⟩
    · have hEq := hU (m', b') ⟨hl2, hl1⟩; cases congrArg Prod.fst hEq; cases congrArg Prod.snd hEq; rfl
    · exact absurd (hl2.trans hl1.symm) (ratLt_ne hgt)
    · exact False.elim hl1

private theorem unique_meet_sloped_sloped {m₁ b₁ m₂ b₂ : ReducedRational}
    (hlk : MoultonLineQ.sloped m₁ b₁ ≠ MoultonLineQ.sloped m₂ b₂) :
    ExistsUnique (fun p : MoultonPointQ => moultonIncQ p (.sloped m₁ b₁) ∧ moultonIncQ p (.sloped m₂ b₂)) := by
  if hm : m₁ = m₂ then
    subst hm; refine ⟨.idealSlope m₁, ⟨rfl, rfl⟩, ?_⟩
    rintro (⟨x, _⟩ | _ | _) ⟨h1, h2⟩
    · have hb : b₁ = b₂ := by
        have hEq : evalQ m₁ b₁ x = evalQ m₁ b₂ x := h1.symm.trans h2; unfold evalQ at hEq
        have h0 := congrArg (· - (if ratLt m₁ 0 ∧ ratLt 0 x then twoQ * m₁ else m₁) * x) hEq
        simpa only [LawfulField.add_comm _ b₁, LawfulField.add_comm _ b₂, LawfulField.sub_eq_add_neg,
          LawfulField.add_assoc, LawfulField.add_neg_cancel, LawfulField.add_zero] using h0
      exact absurd (congrArg (MoultonLineQ.sloped m₁) hb) hlk
    · exact congrArg MoultonPointQ.idealSlope h1
    · exact False.elim h1
  else
    obtain ⟨x, hx, hU⟩ := unique_meet_sloped_ne (b₁ := b₁) (b₂ := b₂) hm
    refine ⟨.affine x (evalQ m₁ b₁ x), ⟨rfl, hx⟩, ?_⟩
    rintro (⟨x', _⟩ | _ | _) ⟨h1, h2⟩
    · have hxEq : x' = x := hU x' (h1.symm.trans h2); subst hxEq; exact congrArg (MoultonPointQ.affine x') h1
    · exact absurd (h1.symm.trans h2) hm
    · exact False.elim h1

/-- **Constructive Certified `IsProjectivePlane` for the Rational Moulton Plane `ℳ(ℚ)`**. -/
theorem moultonIncidenceQ_isProjectivePlane : IsProjectivePlane moultonIncidenceQ where
  unique_join p q hpq := by
    cases p with
    | affine x₁ y₁ =>
      cases q with
      | affine _ _ => exact unique_join_aff_aff hpq
      | idealSlope m => exact unique_join_aff_ideal x₁ y₁ m
      | idealVertical => exact unique_join_aff_vert x₁ y₁
    | idealSlope m =>
      cases q with
      | affine x y =>
        obtain ⟨l, ⟨h1, h2⟩, hU⟩ := unique_join_aff_ideal x y m
        exact ⟨l, ⟨h2, h1⟩, fun l' ⟨hl1, hl2⟩ => hU l' ⟨hl2, hl1⟩⟩
      | idealSlope _ =>
        refine ⟨.lineAtInfinity, ⟨trivial, trivial⟩, ?_⟩
        rintro (⟨_, _⟩ | _ | _) ⟨h1, h2⟩ <;> first | exact absurd (congrArg MoultonPointQ.idealSlope (h1.trans h2.symm)) hpq | exact False.elim h1 | rfl
      | idealVertical =>
        refine ⟨.lineAtInfinity, ⟨trivial, trivial⟩, ?_⟩
        rintro (⟨_, _⟩ | _ | _) ⟨h1, h2⟩ <;> first | exact False.elim h1 | exact False.elim h2 | rfl
    | idealVertical =>
      cases q with
      | affine x y =>
        obtain ⟨l, ⟨h1, h2⟩, hU⟩ := unique_join_aff_vert x y
        exact ⟨l, ⟨h2, h1⟩, fun l' ⟨hl1, hl2⟩ => hU l' ⟨hl2, hl1⟩⟩
      | idealSlope _ =>
        refine ⟨.lineAtInfinity, ⟨trivial, trivial⟩, ?_⟩
        rintro (⟨_, _⟩ | _ | _) ⟨h1, h2⟩ <;> first | exact False.elim h1 | exact False.elim h2 | rfl
      | idealVertical => exact absurd rfl hpq
  unique_meet l k hlk := by
    cases l with
    | sloped m₁ b₁ =>
      cases k with
      | sloped _ _ => exact unique_meet_sloped_sloped hlk
      | vertical c =>
        refine ⟨.affine c (evalQ m₁ b₁ c), ⟨rfl, rfl⟩, ?_⟩
        rintro (⟨x, _⟩ | _ | _) ⟨h1, h2⟩ <;> first | (subst h2; exact congrArg (MoultonPointQ.affine x) h1) | exact False.elim h2 | exact False.elim h1
      | lineAtInfinity =>
        refine ⟨.idealSlope m₁, ⟨rfl, trivial⟩, ?_⟩
        rintro (⟨_, _⟩ | _ | _) ⟨h1, h2⟩ <;> first | exact False.elim h2 | exact congrArg MoultonPointQ.idealSlope h1 | exact False.elim h1
    | vertical c₁ =>
      cases k with
      | sloped m₂ b₂ =>
        refine ⟨.affine c₁ (evalQ m₂ b₂ c₁), ⟨rfl, rfl⟩, ?_⟩
        rintro (⟨x, _⟩ | _ | _) ⟨h1, h2⟩ <;> first | (subst h1; exact congrArg (MoultonPointQ.affine x) h2) | exact False.elim h1 | exact False.elim h2
      | vertical _ =>
        refine ⟨.idealVertical, ⟨trivial, trivial⟩, ?_⟩
        rintro (⟨_, _⟩ | _ | _) ⟨h1, h2⟩ <;> first | exact absurd (congrArg MoultonLineQ.vertical (h1.symm.trans h2)) hlk | exact False.elim h1 | rfl
      | lineAtInfinity =>
        refine ⟨.idealVertical, ⟨trivial, trivial⟩, ?_⟩
        rintro (⟨_, _⟩ | _ | _) ⟨h1, h2⟩ <;> first | exact False.elim h2 | exact False.elim h1 | rfl
    | lineAtInfinity =>
      cases k with
      | sloped m₂ _ =>
        refine ⟨.idealSlope m₂, ⟨trivial, rfl⟩, ?_⟩
        rintro (⟨_, _⟩ | _ | _) ⟨h1, h2⟩ <;> first | exact False.elim h1 | exact congrArg MoultonPointQ.idealSlope h2 | exact False.elim h2
      | vertical _ =>
        refine ⟨.idealVertical, ⟨trivial, trivial⟩, ?_⟩
        rintro (⟨_, _⟩ | _ | _) ⟨h1, h2⟩ <;> first | exact False.elim h1 | exact False.elim h2 | rfl
      | lineAtInfinity => exact absurd rfl hlk
  non_degenerate_quadrangle := by
    have h01 : (0 : ReducedRational) ≠ 1 := LawfulField.one_ne_zero.symm
    refine ⟨.idealSlope 0, .idealVertical, .affine 0 0, .affine 1 1, MoultonPointQ.noConfusion, MoultonPointQ.noConfusion,
      MoultonPointQ.noConfusion, MoultonPointQ.noConfusion, MoultonPointQ.noConfusion, (fun h => by cases h), ?_, ?_, ?_, ?_⟩
    · rintro ⟨⟨_, _⟩ | _ | _, h1, h2, h3⟩ <;> first | exact h2 | exact h1 | exact h3
    · rintro ⟨⟨_, _⟩ | _ | _, h1, h2, h3⟩ <;> first | exact h2 | exact h1 | exact h3
    · rintro ⟨⟨_, b⟩ | _ | _, h1, h2, h3⟩
      · cases h1; change (0 : ReducedRational) = evalQ 0 b 0 at h2; change (1 : ReducedRational) = evalQ 0 b 1 at h3
        have h0 : evalQ 0 b 0 = b := by unfold evalQ; simp
        have h1' : evalQ 0 b 1 = b := by unfold evalQ; simp
        rw [h0] at h2; rw [h1'] at h3; exact h01 (h2.trans h3.symm)
      · exact h1
      · exact h2
    · rintro ⟨⟨_, _⟩ | _ | _, h1, h2, h3⟩ <;> first | exact h1 | exact h01 (h2.trans h3.symm) | exact h2

end Proofs.Moulton
