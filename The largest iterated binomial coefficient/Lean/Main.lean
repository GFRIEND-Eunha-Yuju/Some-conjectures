import Grid405
import Iterate405
import Unique405
import Limit405

open Filter Topology
namespace Bruckman

theorem bruckman (d : ℕ) :
    ∃ θ ∈ Set.Ioo (0:ℝ) 1, equation d θ ∧
      (∀ y ∈ Set.Ioo (0:ℝ) 1, equation d y → y = θ) ∧
      ∀ k : ℕ → ℕ, (∀ n, MaxAt d n (k n)) →
        Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 θ) := by
  obtain ⟨θ,hθ,he,hu,hm⟩ := unique_root d
  refine ⟨θ,hθ,he,hu,?_⟩
  intro k hk
  have hy : ∀ᶠ n : ℕ in atTop, (k n : ℝ) / n ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ⟨by positivity, (div_le_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast (hk n).1)⟩
  apply Q405.strict_max_limit (continuous_F d).continuousOn hm hy
  obtain ⟨B,_,hb⟩ := iter_error d
  have low := (((continuous_F d).tendsto θ).comp (Q405.floor_limit hθ)).sub (logerr B)
  rw [sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, Q405.floor_interior hθ] with n hn hj
    have hi := interior hn (hk n)
    apply compare_grid hn ((hk n).2 _ hj.2.le) (posC hj.1 hj.2)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact hb n _ hj.1 hj.2
    · exact hb n _ hi.1 hi.2
  · filter_upwards [hy] with n hn
    change F d ((k n : ℝ) / n) ≤ F d θ
    by_cases hx : (k n : ℝ) / n = θ
    · rw [hx]
    exact (hm _ hn hx).le

end Bruckman
#print axioms Bruckman.bruckman
