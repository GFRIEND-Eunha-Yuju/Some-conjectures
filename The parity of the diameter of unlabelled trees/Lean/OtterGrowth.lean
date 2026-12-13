import OtterEval
import OtterRadius
import OtterDecor
open Filter Topology PowerSeries Finset
namespace Walsh.Otter
noncomputable section

def weighted (r : ℕ → ℝ) (x : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun n => r n * x^n)

@[simp] lemma coeff_weighted (r : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    coeff n (weighted r x) = r n * x^n := by simp [weighted]

lemma H_zero {r : ℕ → ℝ} (h : r 0 = 0) : H r 0 = 0 := by simp [H, h]

lemma weighted_eq (r : ℕ → ℝ) (x : ℝ) :
    weighted r x + weighted (H r) x =
     PowerSeries.mk (fun n => ((∑ d ∈ n.divisors, (d:ℝ)*r d) / (n:ℝ)) * x^n) := by
  ext n
  simp only [map_add, coeff_weighted, coeff_mk, H]
  ring

theorem critical
    (r : ℕ → ℝ) (h0 : r 0 = 0) (hr : ∀ n, 0 ≤ r n)
    (hrec : ∀ x : ℝ, weighted r x = C x * X * subst (weighted r x + weighted (H r) x) (exp ℝ)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 0.38 ∧ HasSum (fun n => r n * ρ^n) 1 ∧
       ρ * Real.exp (1 + ∑' n, H r n * ρ^n) = 1 := by
  have hd := H_nonneg h0 hr
  let F := fun x : ℝ => weighted r x + weighted (H r) x
  have hF0 (x : ℝ) : coeff 0 (F x) = 0 := by simp only [F,map_add,coeff_weighted,h0,H_zero h0,zero_mul,add_zero]
  have hF (x : ℝ) (hx : 0 < x) (n : ℕ) : 0 ≤ coeff n (F x) := by
    simp only [F,map_add,coeff_weighted]
    exact add_nonneg (mul_nonneg (hr n) (pow_nonneg hx.le n))
      (mul_nonneg (hd n) (pow_nonneg hx.le n))
  have hcoeff (x : ℝ) (n : ℕ) : r (n+1) * x^(n+1) =
      x * coeff n (subst (F x) (exp ℝ)) := by
    rw [← coeff_weighted, hrec x, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
  apply radius r (H r) hr hd (H_initial h0 hr)
  · intro x hx hx' hs
    obtain ⟨y,hxy,hy,hy1⟩ := extension_point hx (by linarith)
    exact ⟨y,hxy,H_summable h0 hr hx hs (hx.trans hxy) hy hy1⟩
  · intro x hx m
    have hc := eval_le (F x) (hF x hx) (hF0 x) (by norm_num : (0:ℝ) ≤ 1) m
    simp only [one_pow, mul_one] at hc
    rw [sum_range_succ', h0, zero_mul, add_zero]
    simp only [hcoeff, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hx.le
    simpa only [F,map_add,coeff_weighted,sum_add_distrib] using hc
  · intro x a b hx ha hb
    have hsum : HasSum (fun n => coeff n (F x) * (1:ℝ)^n) (a+b) := by
      simpa only [F, map_add, coeff_weighted, one_pow, mul_one] using ha.add hb
    have he := (eval_sum (F x) (hF x hx) (hF0 x) (by norm_num) hsum).mul_left x
    have ht : HasSum (fun n : ℕ => r (n+1) * x^(n+1)) (x*Real.exp (a+b)) := by
      simpa only [hcoeff, one_pow, mul_one] using he
    have hg := (hasSum_nat_add_iff (f := fun n : ℕ => r n * x^n) 1).mp ht
    simpa [h0] using ha.unique hg

end
end Walsh.Otter

