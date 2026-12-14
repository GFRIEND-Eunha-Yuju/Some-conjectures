import Q472.Height.NumberField

/-!
# Local contributions to the normalized height

The nonarchimedean sum in Mathlib's height formula dominates the sum on
any finite set of distinct places. Applied to a coefficient and its inverse
this bounds the weight of its nonunit places. The remaining place-specific
input is the minimum size of a nonzero local logarithm.
-/

namespace Q472.Arithmetic.Local

open Q472.Height.NumberField
open _root_.Height.AdmissibleAbsValues

variable {P K : Type*} [Field K] [NumberField K]

private theorem finite_posLog_sum_le {V : Type*} (g : V → ℝ)
    (hg : (Function.mulSupport g).Finite) (s : Finset P)
    (v : P → V) (hv : Function.Injective v) :
    (∑ p ∈ s, Real.posLog (g (v p))) ≤ ∑ᶠ q, Real.posLog (g q) := by
  classical
  have hs : Function.support (fun q => Real.posLog (g q)) ⊆
      (↑(s.image v ∪ hg.toFinset) : Set V) := by
    intro q hq
    apply Finset.mem_union.mpr
    right
    apply hg.mem_toFinset.mpr
    change g q ≠ 1
    intro heq
    change Real.posLog (g q) ≠ 0 at hq
    exact hq (by rw [heq, Real.posLog_one])
  rw [finsum_eq_sum_of_support_subset _ hs]
  calc
    _ = ∑ q ∈ s.image v, Real.posLog (g q) := by rw [Finset.sum_image hv.injOn]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => Real.posLog_nonneg)

/-- Each finite subfamily of nonarchimedean places contributes at most
the absolute logarithmic height, with the field degree divided out. -/
theorem posLog_sum_le (x : Kˣ) (s : Finset P)
    (v : P → nonarchAbsVal (K := K)) (hv : Function.Injective v) :
    (∑ p ∈ s, Real.posLog ((v p).val (x : K)) / (Module.finrank ℚ K : ℝ)) ≤
      height x := by
  rw [← Finset.sum_div, height, _root_.Height.logHeight₁_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine le_trans ?_ (le_add_of_nonneg_left ?_)
  · exact finite_posLog_sum_le (fun q : nonarchAbsVal (K := K) => q.val (x : K))
      (hasFiniteMulSupport (Units.ne_zero x)) s v hv
  · rw [_root_.NumberField.sum_archAbsVal_eq]
    exact Finset.sum_nonneg fun _ _ => nsmul_nonneg Real.posLog_nonneg _

/-- A lower bound for the logarithmic cost of each nonunit place gives a
global bound by twice the coefficient height, independently of the support. -/
theorem support_le (x : Kˣ) (s : Finset P)
    (v : P → nonarchAbsVal (K := K)) (hv : Function.Injective v)
    (w : P → ℝ)
    (hw : ∀ p ∈ s,
      w p ≤ Real.log ((v p).val (x : K)) / (Module.finrank ℚ K : ℝ) ∨
      w p ≤ Real.log ((v p).val ((x : K)⁻¹)) / (Module.finrank ℚ K : ℝ)) :
    (∑ p ∈ s, w p) ≤ 2 * height x := by
  have hinv := posLog_sum_le x⁻¹ s v hv
  rw [height_inv] at hinv
  simp only [Units.val_inv_eq_inv_val] at hinv
  rw [two_mul]
  refine le_trans ?_ (add_le_add (posLog_sum_le x s v hv) hinv)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro p hp
  have hd : 0 ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have log_le (a : ℝ) : Real.log a ≤ Real.posLog a := le_max_right 0 _
  rcases hw p hp with h | h
  · refine le_trans ?_ (le_add_of_nonneg_right (div_nonneg Real.posLog_nonneg hd))
    exact h.trans (div_le_div_of_nonneg_right (log_le _) hd)
  · refine le_trans ?_ (le_add_of_nonneg_left (div_nonneg Real.posLog_nonneg hd))
    exact h.trans (div_le_div_of_nonneg_right (log_le _) hd)

end Q472.Arithmetic.Local
