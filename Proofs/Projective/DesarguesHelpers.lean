module

public import Theory.Incidence
public import Proofs.Projective.Exterior
public import Proofs.Canonical
import Proofs.Algebra.FieldLemmas
import Proofs.Projective.Plane

public section

/-!
# Proofs.Projective.DesarguesHelpers (Layer 3 — Side-Line & Vector-Sum Helpers for Desargues)

Constructive (`0 Classical.choice`) helper lemmas used privately by `Proofs.Projective.Desargues`.
-/

namespace Proofs.Projective

open Realizations Realizations.ProjectivePlane Theory.Incidence
open Proofs.Algebra Proofs.Algebra.LawfulField Proofs.Canonical

variable {F : Type} [ComputableField F] [LawfulField F]

theorem side_lines_ne {a₁ b₁ a₂ b₂ : HomogeneousPoint F}
    {la lb l₁ l₂ : HomogeneousLine F}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) (hl : la ≠ lb)
    (ha₁ : (homogeneousIncidence F).incident a₁ la) (ha₂ : (homogeneousIncidence F).incident a₂ la)
    (hb₁ : (homogeneousIncidence F).incident b₁ lb) (hb₂ : (homogeneousIncidence F).incident b₂ lb)
    (h1a : (homogeneousIncidence F).incident a₁ l₁) (h1b : (homogeneousIncidence F).incident b₁ l₁)
    (h2a : (homogeneousIncidence F).incident a₂ l₂) (h2b : (homogeneousIncidence F).incident b₂ l₂) :
    l₁ ≠ l₂ := fun heq => by
  subst heq
  have hP := homogeneousIncidence_isProjectivePlane (F := F)
  rcases hP.unique_join a₁ a₂ ha with ⟨_, _, hUa⟩
  rcases hP.unique_join b₁ b₂ hb with ⟨_, _, hUb⟩
  exact hl (((hUa la ⟨ha₁, ha₂⟩).trans (hUa l₁ ⟨h1a, h2a⟩).symm).trans
            ((hUb l₁ ⟨h1b, h2b⟩).trans (hUb lb ⟨hb₁, hb₂⟩).symm))

theorem scale_diff_eq {a₁ a₂ b₁ b₂ o : PointCoordinates F}
    (ha : o = subtractPoints a₁ a₂) (hb : o = subtractPoints b₁ b₂) :
    subtractPoints a₁ b₁ = subtractPoints a₂ b₂ := by
  have sub_eq : ∀ x₁ x₂ y₁ y₂ z : F, z = x₁ - x₂ → z = y₁ - y₂ → x₁ - y₁ = x₂ - y₂ :=
    fun x₁ x₂ y₁ y₂ z h1 h2 => eq_of_sub_eq_zero (by
      have h0 : (x₁ - x₂) - (y₁ - y₂) = 0 := by rw [← h1, ← h2, sub_self]
      have hEq : (x₁ - y₁) - (x₂ - y₂) = (x₁ - x₂) - (y₁ - y₂) := by
        simp only [LawfulField.sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
      rw [hEq, h0])
  apply PointCoordinates.ext <;> dsimp only [subtractPoints]
  · exact sub_eq _ _ _ _ o.x (congrArg PointCoordinates.x ha) (congrArg PointCoordinates.x hb)
  · exact sub_eq _ _ _ _ o.y (congrArg PointCoordinates.y ha) (congrArg PointCoordinates.y hb)
  · exact sub_eq _ _ _ _ o.z (congrArg PointCoordinates.z ha) (congrArg PointCoordinates.z hb)

theorem bracket_sum_zero {p q r : PointCoordinates F}
    (h : addPoints (addPoints p q) r = ⟨0, 0, 0⟩) : exteriorBracket p q r = 0 := by
  have hr : r = scalePoint (addPoints p q) (-1) := by
    apply PointCoordinates.ext <;> dsimp only [scalePoint, addPoints] <;>
      first
      | (have hx := congrArg PointCoordinates.x h; dsimp only [addPoints] at hx;
         rw [LawfulField.add_comm] at hx; simpa using eq_neg_of_add_eq_zero hx)
      | (have hy := congrArg PointCoordinates.y h; dsimp only [addPoints] at hy;
         rw [LawfulField.add_comm] at hy; simpa using eq_neg_of_add_eq_zero hy)
      | (have hz := congrArg PointCoordinates.z h; dsimp only [addPoints] at hz;
         rw [LawfulField.add_comm] at hz; simpa using eq_neg_of_add_eq_zero hz)
  rw [hr, exteriorBracket_scale_3, exteriorBracket_add_3,
      exteriorBracket_self13, exteriorBracket_self23, LawfulField.add_zero, mul_zero]

/-- Any cyclic triple of differences `(u - v, v - w, w - u)` has vanishing exterior bracket. -/
theorem bracket_subtract_cycle (u v w : PointCoordinates F) :
    exteriorBracket (subtractPoints u v) (subtractPoints v w) (subtractPoints w u) = 0 := by
  apply bracket_sum_zero
  have c0 : ∀ x y z : F, ((x - y) + (y - z)) + (z - x) = 0 := fun x y z => by
    simp only [LawfulField.sub_eq_add_neg]
    have h : ((x + -y) + (y + -z)) + (z + -x) = (x + -x) + ((-y + y) + (-z + z)) := by ac_rfl
    rw [h, LawfulField.add_neg_cancel, neg_add_cancel, neg_add_cancel, LawfulField.add_zero, LawfulField.add_zero]
  apply PointCoordinates.ext <;> exact c0 _ _ _

end Proofs.Projective
