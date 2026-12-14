module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberField

open OAI.NumberTheory.EffectiveVojta

namespace Q472Search

universe u

variable {C : Type u} (M : ManySortedModel C) (F : Fam C)
  [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.Basic] [M.NumberFieldTheory F]

private lemma hit_sum_bounds (xs : List (M.ty F)) :
    0 ≤ (xs.map fun x => M.mean (M.hit x)).sum ∧
    ∀ x ∈ xs, M.mean (M.hit x) ≤ (xs.map fun y => M.mean (M.hit y)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : 0 ≤ M.mean (M.hit a) := M.mean_nonneg (M.hit_nonneg a)
    refine ⟨add_nonneg ha ih.1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_add_of_nonneg_right ih.1
    · exact (ih.2 x hx).trans (le_add_of_nonneg_left ha)

public lemma factor_nonneg (xs : List (M.ty F)) :
    0 ≤ 1 + M.disc F + (xs.map fun x => M.mean (M.hit x)).sum :=
  add_nonneg (add_nonneg zero_le_one (M.disc_nonneg (K := F))) (hit_sum_bounds M F xs).1

/-- Failure at every standard bound forces the scale to be unlimited and each
individual charge to be minor at this scale. -/
public lemma unlimited_minor (xs : List (M.ty F)) (H : M.R)
    (h : ∀ n : ℕ, (n : M.R) * (1 + M.disc F + (xs.map fun x => M.mean (M.hit x)).sum) < H) :
    Unlimited H ∧ Minor H (M.disc F) ∧ ∀ x ∈ xs, Minor H (M.mean (M.hit x)) := by
  obtain ⟨hs, hx⟩ := hit_sum_bounds M F xs
  have hd : 0 ≤ M.disc F := M.disc_nonneg
  have hlt (y : M.R) (hy : y ≤ 1 + M.disc F + (xs.map fun x => M.mean (M.hit x)).sum)
      (n : ℕ) : (n : M.R) * y < H :=
    (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg n)).trans_lt (h n)
  refine ⟨?_, ?_, ?_⟩
  · intro n
    simpa only [mul_one] using
      hlt 1 ((le_add_of_nonneg_right hd).trans (le_add_of_nonneg_right hs)) n
  · intro n
    exact (hlt (M.disc F)
      ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right hs)) n).le
  · intro x hmem n
    exact (hlt (M.mean (M.hit x))
      ((hx x hmem).trans (le_add_of_nonneg_left (add_nonneg zero_le_one hd))) n).le

end Q472Search
