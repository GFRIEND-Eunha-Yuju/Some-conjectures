import Q472.Arithmetic.PowerSum
import Q472.Height.NumberField

/-!
Section 4 of Q472. The two readout identities give a bound on the larger
index in terms of the smaller one. The real ceiling specifies a mathematical
bound. Its use in an algorithm can be replaced by any certified natural
upper bound for the ratio, as in `index_le_of_cost_le`.
-/

namespace Q472.Arithmetic.Compare

variable {K I J : Type*} [Field K] [_root_.NumberField K] [Fintype I] [Fintype J]

noncomputable def bound (a : Kˣ) (x : I → K) (p : I → Polynomial K) : ℕ :=
  ⌈PowerSum.cost x p / _root_.Height.logHeight₁ (a : K)⌉₊ + 1

theorem bound_pos (a : Kˣ) (x : I → K) (p : I → Polynomial K) :
    0 < bound a x p :=
  Nat.succ_pos _

theorem logHeight_pos (a : Kˣ) (ha : ¬ IsOfFinOrder a) :
    0 < _root_.Height.logHeight₁ (a : K) := by
  have hp := Q472.Height.NumberField.height_pos_of_not_isOfFinOrder a ha
  unfold Q472.Height.NumberField.height at hp
  by_contra! h
  exact (not_le.mpr hp) (div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _))

theorem index_le_of_cost_le (a : Kˣ) (x : I → K) (p : I → Polynomial K)
    {n m C : ℕ} (ha : ¬ IsOfFinOrder a)
    (he : (a : K) ^ n = ∑ i, (p i).eval (m : K) * (x i) ^ m)
    (hc : PowerSum.cost x p ≤ (C : ℝ) * _root_.Height.logHeight₁ (a : K)) :
    n ≤ C * (m + 1) := by
  have hs := PowerSum.sum_le x p m
  rw [← he, _root_.Height.logHeight₁_pow] at hs
  by_contra! h
  have hlt : (C : ℝ) * ((m : ℝ) + 1) < (n : ℝ) := by exact_mod_cast h
  apply (not_le.mpr (mul_lt_mul_of_pos_right hlt (logHeight_pos a ha)))
  calc
    (n : ℝ) * _root_.Height.logHeight₁ (a : K) ≤
        PowerSum.cost x p * ((m : ℝ) + 1) := hs
    _ ≤ (C : ℝ) * _root_.Height.logHeight₁ (a : K) * ((m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (C : ℝ) * ((m : ℝ) + 1) * _root_.Height.logHeight₁ (a : K) := by ring

theorem index_le (a : Kˣ) (x : I → K) (p : I → Polynomial K) {n m : ℕ}
    (ha : ¬ IsOfFinOrder a)
    (he : (a : K) ^ n = ∑ i, (p i).eval (m : K) * (x i) ^ m) :
    n ≤ bound a x p * (m + 1) := by
  apply index_le_of_cost_le a x p ha he
  apply (div_le_iff₀ (logHeight_pos a ha)).mp
  unfold bound
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

theorem indices_le (a : Kˣ) (x : I → K) (p : I → Polynomial K)
    (b : Kˣ) (y : J → K) (q : J → Polynomial K) {n m : ℕ}
    (ha : ¬ IsOfFinOrder a)
    (he : (a : K) ^ n = ∑ i, (p i).eval (m : K) * (x i) ^ m)
    (hb : ¬ IsOfFinOrder b)
    (hf : (b : K) ^ m = ∑ j, (q j).eval (n : K) * (y j) ^ n) :
    n ≤ max (bound a x p) (bound b y q) * (m + 1) ∧
    m ≤ max (bound a x p) (bound b y q) * (n + 1) := by
  constructor
  · exact (index_le a x p ha he).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · exact (index_le b y q hb hf).trans (Nat.mul_le_mul_right _ (le_max_right _ _))

theorem max_index_le (a : Kˣ) (x : I → K) (p : I → Polynomial K)
    (b : Kˣ) (y : J → K) (q : J → Polynomial K) {n m : ℕ}
    (ha : ¬ IsOfFinOrder a)
    (he : (a : K) ^ n = ∑ i, (p i).eval (m : K) * (x i) ^ m)
    (hb : ¬ IsOfFinOrder b)
    (hf : (b : K) ^ m = ∑ j, (q j).eval (n : K) * (y j) ^ n) :
    max n m ≤ max (bound a x p) (bound b y q) * (min n m + 1) := by
  obtain ⟨hn, hm⟩ := indices_le a x p b y q ha he hb hf
  rcases le_total n m with h | h
  · rw [max_eq_right h, min_eq_left h]
    exact hm
  · rw [max_eq_left h, min_eq_right h]
    exact hn

end Q472.Arithmetic.Compare
