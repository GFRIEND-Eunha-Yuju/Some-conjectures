import Mathlib
open PowerSeries
namespace Walsh.Otter

theorem rootedExp (r : ℕ → ℝ) (h0 : r 0 = 0) (h1 : r 1 = 1)
    (hrec : ∀ n : ℕ, (n:ℝ) * r (n+1) =
      ∑ k ∈ Finset.range n, r (n-k) * (∑ d ∈ (k+1).divisors, (d:ℝ) * r d))
    (ρ : ℝ) :
    PowerSeries.mk (fun n => r n * ρ ^ n) =
    PowerSeries.C ρ * PowerSeries.X * PowerSeries.subst (PowerSeries.mk
      (fun n => ((∑ d ∈ n.divisors, (d:ℝ)*r d) / (n:ℝ)) * ρ ^ n)) (PowerSeries.exp ℝ) := by
  let L : PowerSeries ℝ := PowerSeries.mk
    (fun n => ((∑ d ∈ n.divisors, (d:ℝ)*r d) / (n:ℝ)) * ρ ^ n)
  let E := PowerSeries.subst L (PowerSeries.exp ℝ)
  have hL : constantCoeff L = 0 := by simp [L]
  have hs : HasSubst L := HasSubst.of_constantCoeff_zero hL
  have hE : PowerSeries.derivative E = PowerSeries.derivative L * E := by
    unfold E
    rw [derivative_subst hs, derivative_exp]
    ring
  have hc : ∀ n : ℕ, r (n+1) * ρ ^ n = coeff n E := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        rw [coeff_zero_eq_constantCoeff]
        simp [h1]
        change 1 = MvPowerSeries.constantCoeff (PowerSeries.subst L (PowerSeries.exp ℝ))
        rw [constantCoeff_subst_of_constantCoeff_zero hL]
        simp
      | succ n =>
        have hd := congrArg (coeff n) hE
        rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (PowerSeries.derivative L) * coeff j E)] at hd
        apply mul_left_cancel₀ (show ((n+1:ℕ):ℝ) ≠ 0 by positivity)
        calc
          _ = ((n+1:ℕ):ℝ) * r (n+1+1) * ρ ^ (n+1) := by ring
          _ = (∑ k ∈ Finset.range (n+1), coeff k (PowerSeries.derivative L) * coeff (n-k) E) := by
            rw [hrec, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k hk
            have hk' := Finset.mem_range.mp hk
            rw [← ih (n-k) (by omega), coeff_derivative, show n+1-k=n-k+1 by omega]
            simp only [L, coeff_mk]
            rw [show ρ ^ (n+1) = ρ ^ (k+1) * ρ ^ (n-k) by rw [← pow_add]; congr 1; omega]
            have hn : ((k+1:ℕ):ℝ) ≠ 0 := by positivity
            push_cast at hn ⊢
            field_simp

          _ = _ := by rw [← hd]; push_cast; ring
  change _ = C ρ * X * E
  rw [mul_assoc, mul_comm X E]
  ext n
  rw [coeff_mk, coeff_C_mul]
  cases n with
  | zero => simp [h0]
  | succ n => simp; rw [← hc, pow_succ]; ring

end Walsh.Otter
