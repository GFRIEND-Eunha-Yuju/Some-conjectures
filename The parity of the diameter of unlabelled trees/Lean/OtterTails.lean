import Mathlib
open PowerSeries Real Finset
namespace Walsh.Otter

private theorem exp_rem (u : ℝ) :
    exp u ≤ 1 + u + u^2 * exp |u| := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (exp_pos u).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    nlinarith [mul_le_mul_of_nonneg_left h hu]
  · have h' := mul_le_mul_of_nonpos_left (Real.add_one_le_exp u) hu
    have h'' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp |u|) (sq_nonneg u)
    nlinarith [mul_nonneg (sq_nonneg u) (abs_nonneg u)]

private theorem exp_bound (a t : ℝ) (ha : 0 < a) (ht : |t| ≤ a) (n : ℕ) :
    exp (t*n) ≤ 1 + t*n + (t^2 / a^2) * (exp (3*a))^n := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  refine (exp_rem _).trans (add_le_add le_rfl ?_)
  have hl : (a*n)^2 ≤ (exp (a*n))^2 := by
    gcongr
    linarith [Real.add_one_le_exp (a*n)]
  have hr : exp |t*n| ≤ exp (a*n) := by
    rw [abs_mul, abs_of_nonneg hn]
    gcongr
  calc
    _ = (t^2 / a^2) * ((a*n)^2 * exp |t*n|) := by field_simp
    _ ≤ (t^2 / a^2) * ((exp (a*n))^2 * exp (a*n)) := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      push_cast
      ring_nf

private theorem tilt_bound (p : ℕ → ℝ) (μ a S t : ℝ)
    (hp : ∀ n, 0 ≤ p n) (hs : HasSum p 1)
    (hm : HasSum (fun n : ℕ => (n:ℝ)*p n) μ)
    (ha : 0 < a) (ht : |t| ≤ a)
    (hS : HasSum (fun n => p n * exp (3*a)^n) S) (n : ℕ) :
    ∑ j ∈ range (n+1), p j * exp (t*j) ≤ exp (t*μ + (t^2 / a^2)*S) := by
  have H := (hs.add (hm.mul_left t)).add (hS.mul_left (t^2 / a^2))
  refine le_trans ?_ ((H.summable.sum_le_tsum (range (n+1)) ?_).trans ?_)
  · apply sum_le_sum
    intro j _
    convert mul_le_mul_of_nonneg_left (exp_bound a t ha ht j) (hp j) using 1
    ring
  · intro j _
    have := mul_le_mul_of_nonneg_left (exp_bound a t ha ht j) (hp j)
    nlinarith only [this, mul_nonneg (hp j) (exp_pos (t*j)).le]
  · rw [H.tsum_eq]
    linarith [Real.add_one_le_exp (t*μ + (t^2 / a^2)*S)]

private theorem pow_bound (P : PowerSeries ℝ) (hp : ∀ n, 0 ≤ coeff n P)
    (t b : ℝ) (h : ∀ n : ℕ, ∑ j ∈ range (n+1), coeff j P * exp (t*j) ≤ exp b)
    (k n : ℕ) : coeff n (P^k) * exp (t*n) ≤ exp (b*k) := by
  induction k generalizing n with
  | zero =>
    cases n <;> simp [PowerSeries.coeff_one]
  | succ k ih =>
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i P * coeff j (P^k)),
        Finset.sum_mul]
    calc
      _ ≤ ∑ j ∈ range (n+1), (coeff j P * exp (t*j)) * exp (b*k) := by
        apply sum_le_sum
        intro j hj
        have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
        convert mul_le_mul_of_nonneg_left (ih (n-j)) (mul_nonneg (hp j) (exp_pos (t*j)).le) using 1
        rw [Nat.cast_sub hjn]
        have eq : exp (t*(n:ℝ)) = exp (t*j) * exp (t*((n:ℝ)-j)) := by
          rw [← Real.exp_add]
          ring_nf
        rw [eq]
        ring
      _ ≤ exp b * exp (b*k) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (h n) (exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; push_cast; ring_nf

theorem exponential_tails (P : PowerSeries ℝ) (μ : ℝ)
    (hp : ∀ n, 0 ≤ PowerSeries.coeff n P)
    (hs : HasSum (fun n => PowerSeries.coeff n P) 1)
    (hm : HasSum (fun n : ℕ => (n:ℝ)*PowerSeries.coeff n P) μ)
    (hx : ∃ x > (1:ℝ), Summable (fun n => PowerSeries.coeff n P * x^n))
    (ε : ℝ) (he : 0 < ε) :
    ∃ q ∈ Set.Ioo (0:ℝ) 1, ∀ n k : ℕ, k ≤ n → ε*n ≤ |μ*k - n| →
      PowerSeries.coeff n (P^k) ≤ q^n := by
  obtain ⟨x,hx,h⟩ := hx
  let a := Real.log x / 3
  have ha : 0 < a := div_pos (Real.log_pos hx) (by norm_num)
  obtain ⟨S,hS⟩ := h
  have hx' : exp (3*a) = x := by
    unfold a
    rw [show 3*(Real.log x / 3) = Real.log x by ring, Real.exp_log (by linarith)]
  rw [← hx'] at hS
  let d := min a (ε * a^2 / (2*(|S|+1)))
  have hd : 0 < d := lt_min ha (by positivity)
  have hd' : d * (2*(|S|+1)) ≤ ε*a^2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have small : d^2 / a^2 * S ≤ d*ε/2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hd' hd.le,
      mul_le_mul_of_nonneg_left (le_abs_self S) (sq_nonneg d), sq_nonneg d]
  refine ⟨exp (-d*ε/2), ⟨exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩, ?_⟩
  intro n k hkn hnk
  obtain ⟨t,ht,hsg⟩ : ∃ t : ℝ, |t| = d ∧ t * (μ*k - n) ≤ -d * ε * n := by
    rcases le_abs.mp hnk with h1|h2
    · exact ⟨-d, by rw [abs_neg, abs_of_pos hd], by nlinarith [mul_le_mul_of_nonneg_left h1 hd.le]⟩
    · exact ⟨d, abs_of_pos hd, by nlinarith [mul_le_mul_of_nonneg_left h2 hd.le]⟩
  have ht' : |t| ≤ a := ht.le.trans (min_le_left _ _)
  have hB := pow_bound P hp t _ (tilt_bound _ μ a S t hp hs hm ha ht' hS) k n
  apply le_of_mul_le_mul_right _ (exp_pos (t*n))
  refine hB.trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, show t^2 = d^2 by rw [← ht, sq_abs]]
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
  linarith only [hsg, mul_le_mul_of_nonneg_right small (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left hkn' (show 0 ≤ d*ε/2 by positivity)]

end Walsh.Otter
