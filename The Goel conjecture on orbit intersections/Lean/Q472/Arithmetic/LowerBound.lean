import Q472.Arithmetic.Assembly
import Q472.Arithmetic.Compare

/-!
Integer upper bounds for the two real ceilings in §4. The inputs are an
upper bound for the numerator and reciprocal lower bounds for the heights.
-/

namespace Q472.Arithmetic.LowerBound

open Q472.Height.NumberField

variable {K P I J : Type*} [Field K] [_root_.NumberField K] [Fintype I] [Fintype J]

private theorem ceil_div_le {u d : ℝ} {B L : ℕ} (hL : 0 < L)
    (hd : 1 / (L : ℝ) ≤ d) (hu : u ≤ (B : ℝ)) :
    ⌈u / d⌉₊ ≤ B * L := by
  have hpos : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hdpos : 0 < d := (div_pos zero_lt_one hpos).trans_le hd
  have hmul : 1 ≤ (L : ℝ) * d := by
    rw [mul_comm]
    exact (div_le_iff₀ hpos).mp hd
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ hdpos).mpr
  rw [Nat.cast_mul, mul_assoc]
  exact hu.trans (le_mul_of_one_le_right (Nat.cast_nonneg B) hmul)

theorem bound_le (x : I ⊕ J → Kˣ) {S : Places K P}
    {p : I ⊕ J → Polynomial K} {H : ℝ} {B L : ℕ} (hL : 0 < L)
    (hl : ∀ i k : I, i ≠ k → 1 / (L : ℝ) ≤ height (x (Sum.inl i) / x (Sum.inl k)))
    (hr : ∀ j k : J, j ≠ k → 1 / (L : ℝ) ≤ height (x (Sum.inr j) / x (Sum.inr k)))
    (hB : Assembly.numerator S x p H ≤ (B : ℝ)) :
    Assembly.bound S x p H ≤ B * L := by
  have h1 : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L from hL)
  have hrec : 1 / (L : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hL : 0 < (L : ℝ))).mpr
    rw [one_mul]
    exact h1
  unfold Assembly.bound Assembly.gap
  exact ceil_div_le hL (le_min
    (Gap.le_gap (fun i : I => x (Sum.inl i)) hrec hl)
    (Gap.le_gap (fun j : J => x (Sum.inr j)) hrec hr)) hB

theorem compare_le (a : Kˣ) (x : I → K) (p : I → Polynomial K) {B L : ℕ}
    (hL : 0 < L) (ha : 1 / (L : ℝ) ≤ height a)
    (hc : PowerSum.cost x p ≤ (B : ℝ)) :
    Compare.bound a x p ≤ B * L + 1 := by
  have hdeg : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hdeg₁ : 1 ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from hdeg)
  have hbase : 1 / (L : ℝ) ≤ _root_.Height.logHeight₁ (a : K) := by
    unfold Q472.Height.NumberField.height at ha
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ 1 / (L : ℝ)) hdeg₁).trans
      ((le_div_iff₀ (Nat.cast_pos.mpr hdeg : 0 < (Module.finrank ℚ K : ℝ))).mp ha)
  unfold Compare.bound
  exact add_le_add (ceil_div_le hL hbase hc) le_rfl

end Q472.Arithmetic.LowerBound
