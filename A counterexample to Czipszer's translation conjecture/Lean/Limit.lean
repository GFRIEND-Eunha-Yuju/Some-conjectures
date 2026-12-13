import Mathlib

namespace Cz
open Filter Topology

-- Use one quotient estimate, avoiding separate residue classes and subsequences.
theorem limit (M : ℕ → ℕ)
    (h : ∀ m n t : ℕ, 0 < m → 0 < n → 0 < t → n ≤ t*m → M n ≤ t * M m) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => (M n : ℝ) / n) atTop (𝓝 L) ∧
      IsGLB {x : ℝ | ∃ m : ℕ, 0 < m ∧ x = (M m : ℝ) / m} L := by
  let S := {x : ℝ | ∃ m : ℕ, 0 < m ∧ x = (M m : ℝ) / m}
  have hn : S.Nonempty := ⟨_, 1, Nat.zero_lt_one, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro x ⟨m, hm, rfl⟩
    positivity
  have hg := isGLB_csInf hn hb
  refine ⟨sInf S, tendsto_order.2 ⟨?_, ?_⟩, hg⟩
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
    exact lt_of_lt_of_le ha (hg.1 ⟨n, hn', rfl⟩)
  · intro b hb'
    obtain ⟨_, ⟨m, hm, rfl⟩, hmb⟩ := exists_lt_of_csInf_lt hn hb'
    have ht : Tendsto (fun n : ℕ => (M m : ℝ) / m + (M m : ℝ) / n)
        atTop (𝓝 ((M m : ℝ) / m)) := by
      simpa using (tendsto_const_nhds (x := (M m : ℝ) / m)).add
        (tendsto_const_nhds (x := (M m : ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [ht.eventually (gt_mem_nhds hmb), eventually_gt_atTop (0 : ℕ)]
      with n hn' hn0
    have hnm : n ≤ (n / m + 1) * m := by
      rw [Nat.add_mul, one_mul, Nat.mul_comm (n / m)]
      have h1 := Nat.mod_add_div n m
      have h2 := Nat.mod_lt n hm
      omega
    have hu : (M n : ℝ) ≤ ((n / m : ℕ) + 1 : ℝ) * (M m : ℝ) := by
      exact_mod_cast h m n (n / m + 1) hm hn0 (Nat.succ_pos _) hnm
    have hd : ((n / m : ℕ) : ℝ) * m ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n m
    refine lt_of_le_of_lt ?_ hn'
    change (M n : ℝ) / n ≤ (M m : ℝ) / m + (M m : ℝ) / n
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (M m))]

end Cz

