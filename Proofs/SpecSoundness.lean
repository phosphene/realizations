import Theory.Incidence
import Spec.Checks

/-!
# Proofs.SpecSoundness (Layer 3 — Generic `Spec → Theory` Reflection Bridge)

Proves once—purely constructively in Lean 4 `Init` (zero `Classical.choice`, zero coordinates)—
that any `Spec.FiniteIncidence P L` with exhaustive `pts`/`lns` lists passing
`Spec.FiniteIncidence.checkProjectivePlane` genuinely instantiates `Theory.Incidence.ProjectivePlane P L`.
-/

namespace Proofs.SpecSoundness

open Theory.Incidence
open Spec

private theorem existsUnique_of_filter_len_one {α : Type} {xs : List α} {f : α → Bool}
    (hAll : ∀ a : α, a ∈ xs)
    (hLen : (xs.filter f).length = 1) :
    ExistsUnique (fun a : α => f a = true) := by
  match hEq : xs.filter f with
  | [a₀] =>
    have hMem : a₀ ∈ xs.filter f := hEq ▸ List.mem_cons_self
    have hFa₀ : f a₀ = true := (List.mem_filter.mp hMem).2
    refine ⟨a₀, hFa₀, fun y hy => ?_⟩
    have hyMem : y ∈ xs.filter f := List.mem_filter.mpr ⟨hAll y, hy⟩
    rw [hEq] at hyMem
    exact List.mem_singleton.mp hyMem
  | [] => simp [hEq] at hLen
  | _ :: _ :: _ => simp [hEq] at hLen

private theorem not_collinear_of_check {P L : Type} (S : FiniteIncidence P L)
    (hLns : ∀ l : L, l ∈ S.lns) {a b c : P}
    (hNot : S.collinear a b c = false) :
    ¬ @collinear P L ⟨fun p l => S.inc p l = true⟩ a b c := by
  rintro ⟨l, ha, hb, hc⟩
  have hAny : S.collinear a b c = true := by
    unfold FiniteIncidence.collinear
    refine List.any_eq_true.mpr ⟨l, hLns l, ?_⟩
    simp only [Bool.and_eq_true]
    exact ⟨⟨ha, hb⟩, hc⟩
  rw [hNot] at hAny
  exact Bool.false_ne_true hAny

/-- Generic `Spec → Theory` reflection bridge:
    lifts any verified `Spec.FiniteIncidence` into a genuine `Theory.Incidence.ProjectivePlane`. -/
@[instance_reducible]
def toProjectivePlane {P L : Type} [DecidableEq P] [DecidableEq L]
    (S : FiniteIncidence P L) (p₁ p₂ p₃ p₄ : P)
    (hPts : ∀ p : P, p ∈ S.pts) (hLns : ∀ l : L, l ∈ S.lns)
    (hCheck : S.checkProjectivePlane p₁ p₂ p₃ p₄ = true) :
    ProjectivePlane P L := by
  unfold FiniteIncidence.checkProjectivePlane at hCheck
  simp only [Bool.and_eq_true] at hCheck
  rcases hCheck with ⟨⟨hJoin, hMeet⟩, hFrame⟩
  refine
    { incident := fun p l => S.inc p l = true
      unique_join := fun a b hab => ?_
      unique_meet := fun l m hlm => ?_
      non_degenerate_quadrangle := ?_ }
  · have h1 := List.all_eq_true.mp hJoin a (hPts a)
    have h2 := List.all_eq_true.mp h1 b (hPts b)
    have hne : (a == b) = false := beq_false_of_ne hab
    rw [hne] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h2
    have hEU := existsUnique_of_filter_len_one hLns h2
    rcases hEU with ⟨l₀, hl₀, hUniq⟩
    simp only [Bool.and_eq_true] at hl₀
    exact ⟨l₀, hl₀, fun y hy => hUniq y (by simp [hy.1, hy.2])⟩
  · have h1 := List.all_eq_true.mp hMeet l (hLns l)
    have h2 := List.all_eq_true.mp h1 m (hLns m)
    have hne : (l == m) = false := beq_false_of_ne hlm
    rw [hne] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h2
    have hEU := existsUnique_of_filter_len_one hPts h2
    rcases hEU with ⟨p₀, hp₀, hUniq⟩
    simp only [Bool.and_eq_true] at hp₀
    exact ⟨p₀, hp₀, fun y hy => hUniq y (by simp [hy.1, hy.2])⟩
  · unfold FiniteIncidence.checkFrame at hFrame
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hFrame
    rcases hFrame with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h12, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩, hc123⟩, hc124⟩, hc134⟩, hc234⟩
    exact ⟨p₁, p₂, p₃, p₄, h12, h13, h14, h23, h24, h34,
      not_collinear_of_check S hLns hc123,
      not_collinear_of_check S hLns hc124,
      not_collinear_of_check S hLns hc134,
      not_collinear_of_check S hLns hc234⟩

end Proofs.SpecSoundness
