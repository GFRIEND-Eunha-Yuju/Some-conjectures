import Mathlib

open Filter Topology Finset
noncomputable section
namespace Walsh.Otter

private def otPrefix (r : ℕ → ℝ) (x : ℝ) (m : ℕ) := ∑ n ∈ range m, r n * x ^ n

theorem extension_point {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ < 1) :
    ∃ x > ρ, x ^ 2 < ρ ∧ x < 1 := by
  have h : ρ < Real.sqrt ρ := by
    nlinarith [Real.sq_sqrt hρ.le, Real.sqrt_nonneg ρ]
  obtain ⟨x, hρx, hx⟩ := exists_between h
  exact ⟨x, hρx, by nlinarith [Real.sq_sqrt hρ.le], by nlinarith [Real.sq_sqrt hρ.le]⟩

theorem radius (r d : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hd : ∀ n, 0 ≤ d n)
    (hi : ∀ m : ℕ, (∑ n ∈ range m, d n * (0.1:ℝ)^n) ≤ ∑ n ∈ range m, r n * (0.1:ℝ)^n)
    (hext : ∀ x : ℝ, 0 < x → x ≤ 0.38 → Summable (fun n => r n * x^n) →
      ∃ y > x, Summable (fun n => d n * y^n))
    (hstep : ∀ x : ℝ, 0 < x → ∀ m : ℕ,
      (∑ n ∈ range (m+1), r n * x^n) ≤
        x * Real.exp ((∑ n ∈ range m, r n * x^n) + ∑ n ∈ range m, d n * x^n))
    (heq : ∀ (x a b : ℝ), 0 < x → HasSum (fun n => r n * x^n) a →
      HasSum (fun n => d n * x^n) b → a = x * Real.exp (a+b)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 0.38 ∧ HasSum (fun n => r n * ρ^n) 1 ∧
       ρ * Real.exp (1 + ∑' n, d n * ρ^n) = 1 := by
  let S := Set.Icc (0.1:ℝ) 0.38 ∩ ⋂ m : ℕ, {x | otPrefix r x m ≤ 1}
  have hc : IsCompact S := by
    refine isCompact_Icc.inter_right (isClosed_iInter fun m => ?_)
    exact isClosed_le (by unfold otPrefix; fun_prop) continuous_const
  have hi0 : (0.1:ℝ) ∈ S := by
    refine ⟨by constructor <;> norm_num, Set.mem_iInter.mpr ?_⟩
    intro m
    change otPrefix r 0.1 m ≤ 1
    induction m with
    | zero => simp [otPrefix]
    | succ m ih =>
      refine (hstep _ (by norm_num : (0:ℝ) < 0.1) m).trans ?_
      have ht : otPrefix d 0.1 m ≤ 1 := (hi m).trans ih
      apply le_trans (b := (0.1:ℝ)*Real.exp 2)
      · gcongr
        exact (add_le_add ih ht).trans (by norm_num)
      · rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn ⟨_,hi0⟩ (continuous_id.continuousOn)
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1.1
  have hr0 : ∀ n, 0 ≤ r n * x^n := fun n => mul_nonneg (hr n) (pow_nonneg hx0.le n)
  have hbound : ∀ m, (∑ n ∈ range m, r n * x^n) ≤ 1 := fun m => Set.mem_iInter.mp hx.2 m
  have hs := summable_of_sum_range_le hr0 hbound
  obtain ⟨y, hxy, hys⟩ := hext x hx0 hx.1.2 hs
  let a := ∑' n, r n * x^n
  let b := fun z : ℝ => ∑' n, d n * z^n
  have hd0 : ∀ n, 0 ≤ d n * x^n := fun n => mul_nonneg (hd n) (pow_nonneg hx0.le n)
  have hds : Summable (fun n => d n * x^n) := by
    refine Summable.of_nonneg_of_le hd0 (fun n => ?_) hys
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hxy.le n) (hd n)
  have ha : a ≤ 1 := le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall hbound)
  have hb : 0 ≤ b x := tsum_nonneg hd0
  have hfix : a = x * Real.exp (a + b x) := heq _ _ _ hx0 hs.hasSum hds.hasSum
  have hcmp : x * Real.exp (1 + b x) ≤ 1 := by
    have hl := Real.add_one_le_exp (a - 1)
    rw [show a + b x = 1 + b x + (a - 1) by ring, Real.exp_add, ← mul_assoc] at hfix
    apply le_of_mul_le_mul_right _ (Real.exp_pos (a-1))
    rw [← hfix, one_mul]
    linarith
  have hx1 : x < 0.38 := by
    have h1 : x * Real.exp 1 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : 1 ≤ 1+b x)) hx0.le).trans hcmp
    nlinarith [Real.exp_one_gt_d9]
  have hae : a = 1 := by
    by_contra hne
    have hstrict : x * Real.exp (1 + b x) < 1 := by
      have hl := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
      rw [show a + b x = 1 + b x + (a - 1) by ring, Real.exp_add, ← mul_assoc] at hfix
      apply lt_of_mul_lt_mul_right _ (Real.exp_pos (a-1)).le
      rw [← hfix, one_mul]
      linarith
    have hbcont : ContinuousOn b (Set.Icc 0 y) := by
      apply continuousOn_tsum (u := fun n => d n * y^n)
      · intro n
        fun_prop
      · exact hys
      · intro n z hz
        rw [Real.norm_of_nonneg (mul_nonneg (hd n) (pow_nonneg hz.1 n))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 hz.2 n) (hd n)
    have hbc := hbcont.continuousAt (Icc_mem_nhds hx0 hxy)
    have hc' : ContinuousAt (fun z => z * Real.exp (1+b z)) x :=
      continuousAt_id.mul (continuousAt_const.add hbc).rexp
    have hnb : ∀ᶠ z in 𝓝 x, z * Real.exp (1+b z) < 1 :=
      hc'.eventually (gt_mem_nhds hstrict)
    obtain ⟨z,hzx,hzy,hz1,hz⟩ : ∃ z : ℝ, x < z ∧ z < y ∧ z < 0.38 ∧ z * Real.exp (1+b z) < 1 := by
      have hh : ∀ᶠ z in 𝓝 x, z < y ∧ z < 0.38 ∧ z * Real.exp (1+b z) < 1 := by
        filter_upwards [gt_mem_nhds hxy,gt_mem_nhds hx1,hnb] with z h1 h2 h3 using ⟨h1,h2,h3⟩
      exact hh.exists_gt
    have hz0 := hx0.trans hzx
    have hzpos : ∀ n, 0 ≤ d n * z^n := fun n => mul_nonneg (hd n) (pow_nonneg hz0.le n)
    have hzs : Summable (fun n => d n * z^n) := Summable.of_nonneg_of_le hzpos
      (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0.le hzy.le n) (hd n)) hys
    have hm : z ∈ S := by
      refine ⟨⟨hx.1.1.trans hzx.le,hz1.le⟩, Set.mem_iInter.mpr ?_⟩
      intro m
      change otPrefix r z m ≤ 1
      induction m with
      | zero => simp [otPrefix]
      | succ m ih =>
        exact (hstep z hz0 m).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (add_le_add ih (hzs.sum_le_tsum (range m) (fun n _ => hzpos n)))) hz0.le).trans hz.le)
    exact hzx.not_ge (hmax hm)
  exact ⟨x,hx0,hx1.le,hs.hasSum_iff.mpr hae,by rw [hae] at hfix; exact hfix.symm⟩

end Walsh.Otter

