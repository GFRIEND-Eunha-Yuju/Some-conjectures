import Mathlib

namespace Smith

open Filter Finset

theorem inter {R : ℕ → ℕ} {f g : ℕ → ℕ → Prop} {h : Fin 14 → ℕ → ℕ → Prop}
    [∀ k, DecidablePred (f k)] [∀ k, DecidablePred (g k)] [∀ i k, DecidablePred (h i k)]
    (hf : Filter.Tendsto (fun k : ℕ => (((Finset.range (R k)).filter (f k)).card : ℝ) / (R k : ℝ)) Filter.atTop (nhds ((1:ℝ)/14^14)))
    (hg : Filter.Tendsto (fun k : ℕ => (((Finset.range (R k)).filter (g k)).card : ℝ) / (R k : ℝ)) Filter.atTop (nhds 0))
    (hh : ∀ i, Filter.Tendsto (fun k : ℕ => (((Finset.range (R k)).filter (h i k)).card : ℝ) / (R k : ℝ)) Filter.atTop (nhds 0)) :
    ∀ᶠ k in Filter.atTop, ∃ m, f k m ∧ ¬ g k m ∧ ∀ i, ¬ h i k m := by
  have ht : Tendsto (fun k => ∑ i, (((range (R k)).filter (h i k)).card : ℝ) / (R k : ℝ))
      atTop (nhds (∑ _i : Fin 14, (0 : ℝ))) :=
    tendsto_finsetSum _ (fun i _ => hh i)
  have lt : (0 : ℝ) + (∑ _i : Fin 14, (0 : ℝ)) < 1 / 14^14 := by simp
  filter_upwards [(hg.add ht).eventually_lt hf lt] with k hk
  by_contra! hn
  let S := range (R k)
  let H := fun i => S.filter (h i k)
  have sub : S.filter (f k) ⊆ (S.filter (g k) ∪ univ.biUnion H) := by
    intro m hm
    obtain ⟨ms, mf⟩ := mem_filter.mp hm
    apply mem_union.mpr
    by_cases mg : g k m
    · exact Or.inl (mem_filter.mpr ⟨ms, mg⟩)
    obtain ⟨i, mi⟩ := hn m mf mg
    exact Or.inr (mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨ms, mi⟩⟩)
  have bound : (S.filter (f k)).card ≤ (S.filter (g k)).card + ∑ i, (H i).card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le) _))
  have br : ((S.filter (f k)).card : ℝ) ≤ ((S.filter (g k)).card : ℝ) + ∑ i, ((H i).card : ℝ) := by
    exact_mod_cast bound
  change ((S.filter (g k)).card : ℝ) / (R k : ℝ) + (∑ i, ((H i).card : ℝ) / (R k : ℝ)) <
    ((S.filter (f k)).card : ℝ) / (R k : ℝ) at hk
  rw [← Finset.sum_div, ← add_div] at hk
  exact (not_le.mpr hk) (div_le_div_of_nonneg_right br (Nat.cast_nonneg _))

end Smith

