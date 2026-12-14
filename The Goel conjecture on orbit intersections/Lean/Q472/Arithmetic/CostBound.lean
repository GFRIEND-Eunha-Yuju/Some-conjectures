import Q472.Arithmetic.PowerSum
import Q472.Arithmetic.Coefficients

/-!
Uniform integer majorants for the unnormalized height estimates of §4.
Only an upper bound for the input heights, the degree, the total weight
and the number of terms enter the two natural-number expressions.
-/

namespace Q472.Arithmetic.CostBound

open _root_.Height

def poly (B d w : ℕ) : ℕ := w * (d + 1) + (d + 1) * (B + d * w)

def powers (B d w t : ℕ) : ℕ := w * t + t * (poly B d w * 2 + B)

private theorem abs_log_le (n : ℕ) : |Real.log (n : ℝ)| ≤ (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst n
    simp
  · have h₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    rw [abs_of_nonneg (Real.log_nonneg h₁)]
    exact (Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one h₁)).trans
      (sub_le_self _ zero_le_one)

private theorem sum_le {α : Type*} (s : Finset α) (f : α → ℝ) (t M : ℕ)
    (hs : s.card ≤ t) (hf : ∀ i ∈ s, f i ≤ (M : ℝ)) :
    (∑ i ∈ s, f i) ≤ ((t * M : ℕ) : ℝ) := by
  calc
    _ ≤ ∑ _i ∈ s, (M : ℝ) := Finset.sum_le_sum hf
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (Nat.cast_nonneg M)

variable {K I : Type*} [Field K] [NumberField K] [Fintype I]

theorem poly_le (p : Polynomial K) {B d w : ℕ} (hw : totalWeight K ≤ w)
    (hd : p.natDegree ≤ d) (hh : ∀ k, logHeight₁ (p.coeff k) ≤ (B : ℝ)) :
    Poly.cost p ≤ (poly B d w : ℝ) := by
  have hk : ∀ k ∈ p.support, k ≤ d := fun _ h =>
    (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp h)).trans hd
  have hcard : p.support.card ≤ d + 1 := by
    have hsub : p.support ⊆ Finset.range (d + 1) := fun k h =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hk k h))
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  unfold Poly.cost poly
  rw [Nat.cast_add]
  refine add_le_add ?_ (sum_le p.support _ (d + 1) (B + d * w) hcard ?_)
  · rw [Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.mpr hw)
      ((abs_log_le _).trans (Nat.cast_le.mpr hcard)) (abs_nonneg _) (Nat.cast_nonneg _)
  · intro k h
    rw [abs_of_nonneg (zero_le_logHeight₁ _), Nat.cast_add, Nat.cast_mul]
    exact add_le_add (hh k) (mul_le_mul (Nat.cast_le.mpr (hk k h))
      (Nat.cast_le.mpr hw) (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem powers_le (x : I → K) (p : I → Polynomial K) {B d w : ℕ}
    (hw : totalWeight K ≤ w) (hd : ∀ i, (p i).natDegree ≤ d)
    (hh : ∀ i k, logHeight₁ ((p i).coeff k) ≤ (B : ℝ))
    (hx : ∀ i, logHeight₁ (x i) ≤ (B : ℝ)) :
    PowerSum.cost x p ≤ (powers B d w (Fintype.card I) : ℝ) := by
  unfold PowerSum.cost powers
  rw [Nat.cast_add]
  refine add_le_add ?_ (sum_le Finset.univ _ (Fintype.card I)
    (poly B d w * 2 + B) (le_of_eq Finset.card_univ) ?_)
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (totalWeight K) : (0 : ℝ) ≤ _),
      Finset.card_univ, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.mpr hw) (abs_log_le _) (abs_nonneg _) (Nat.cast_nonneg _)
  · intro i _
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact add_le_add (mul_le_mul_of_nonneg_right (poly_le (p i) hw (hd i) (hh i))
      (by norm_num)) (hx i)

theorem coeff_le (p : I → Polynomial K) {B d w : ℕ}
    (hw : totalWeight K ≤ w) (hd : ∀ i, (p i).natDegree ≤ d)
    (hh : ∀ i k, logHeight₁ ((p i).coeff k) ≤ (B : ℝ)) :
    Coefficients.cost p ≤ ((Fintype.card I * poly B d w : ℕ) : ℝ) := by
  unfold Coefficients.cost
  exact sum_le Finset.univ _ (Fintype.card I) (poly B d w)
    (le_of_eq Finset.card_univ) fun i _ => poly_le (p i) hw (hd i) (hh i)

end Q472.Arithmetic.CostBound
