import Q472.Arithmetic.Polynomial
import Q472.Height.NumberField
import Q472.Height.Weights

/-!
# Polynomial coefficients on both sides of an encoded block

The base field is the number field of the encoding. Right coefficients
are signed before evaluation. A finite sum of individual polynomial costs
bounds every block, so no enumeration of the minimal blocks is needed.
-/

namespace Q472.Arithmetic.Coefficients

variable {K : Type*} [Field K] [NumberField K]
variable {ι P : Type*} [Fintype ι]

noncomputable def cost (p : ι → Polynomial K) : ℝ := ∑ i, Poly.cost (p i)

theorem cost_nonneg (p : ι → Polynomial K) : 0 ≤ cost p :=
  Finset.sum_nonneg fun i _ => Poly.cost_nonneg (p i)

theorem log_factor (N : ℕ) : 1 ≤ 1 + Real.log ((N : ℝ) + 2) := by
  apply le_add_of_nonneg_right
  apply Real.log_nonneg
  have h : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

theorem eval_le {p : Polynomial K} {a : Kˣ} {n N : ℕ}
    (ha : (a : K) = p.eval (n : K)) (hn : n ≤ N) :
    Height.NumberField.height a ≤ Poly.cost p * (1 + Real.log ((N : ℝ) + 2)) := by
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hd' : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  unfold Height.NumberField.height
  rw [ha]
  calc
    _ ≤ _root_.Height.logHeight₁ (p.eval (n : K)) :=
      div_le_self (_root_.Height.zero_le_logHeight₁ _) hd'
    _ ≤ Poly.cost p * (1 + Real.log ((n : ℝ) + 2)) := Poly.eval_le p n
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Poly.cost_nonneg p)
      exact Real.log_le_log (by positivity) (add_le_add (Nat.cast_le.mpr hn) le_rfl)

theorem coeff_le (p : ι → Polynomial K) (a : ι → Kˣ) {N : ℕ}
    (ha : ∀ i, ∃ n ≤ N, (a i : K) = (p i).eval (n : K)) (i : ι) :
    Height.NumberField.height (a i) ≤ cost p * (1 + Real.log ((N : ℝ) + 2)) := by
  obtain ⟨n, hn, he⟩ := ha i
  refine (eval_le he hn).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact Finset.single_le_sum (f := fun j => Poly.cost (p j))
      (fun j _ => Poly.cost_nonneg (p j)) (Finset.mem_univ i)
  · exact zero_le_one.trans (log_factor N)

theorem block_sum_le (p : ι → Polynomial K) (a : ι → Kˣ) {N : ℕ}
    (ha : ∀ i, ∃ n ≤ N, (a i : K) = (p i).eval (n : K)) (b : Finset ι) :
    (∑ i ∈ b, Height.NumberField.height (a i)) ≤
      cost p * (1 + Real.log ((N : ℝ) + 2)) := by
  unfold cost
  rw [Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ b) ?_)
  · apply Finset.sum_le_sum
    intro i _
    obtain ⟨n, hn, he⟩ := ha i
    exact eval_le he hn
  · intro i _ _
    exact mul_nonneg (Poly.cost_nonneg (p i)) (zero_le_one.trans (log_factor N))

/-- The finite-place input only involves the unit behaviour away from
the fixed bad set and the cost of nonunit support. -/
theorem radical_le (p : ι → Polynomial K) (a : ι → Kˣ) {N : ℕ}
    (ha : ∀ i, ∃ n ≤ N, (a i : K) = (p i).eval (n : K))
    (b : Finset ι) (bad radical : Finset P) (support : ι → Finset P)
    (w : P → ℝ) (hw : ∀ v, 0 ≤ w v) (order : ι → P → ℤ)
    (hdiff : ∀ v ∈ radical, ∃ i ∈ b, ∃ j ∈ b, order i v ≠ order j v)
    (hunit : ∀ i ∈ b, ∀ v ∉ bad, v ∉ support i → order i v = 0)
    (hs : ∀ i ∈ b, (∑ v ∈ support i, w v) ≤ 2 * Height.NumberField.height (a i)) :
    (∑ v ∈ radical, w v) ≤
      ((∑ v ∈ bad, w v) + 2 * cost p) * (1 + Real.log ((N : ℝ) + 2)) := by
  refine (Height.Weights.block_radical_le b bad radical support w hw order
    (fun i => Height.NumberField.height (a i)) hdiff hunit hs).trans ?_
  rw [add_mul, mul_assoc (2 : ℝ)]
  exact add_le_add
    (le_mul_of_one_le_right (Finset.sum_nonneg (fun v _ => hw v)) (log_factor N))
    (mul_le_mul_of_nonneg_left (block_sum_le p a ha b) (by norm_num))

end Q472.Arithmetic.Coefficients
