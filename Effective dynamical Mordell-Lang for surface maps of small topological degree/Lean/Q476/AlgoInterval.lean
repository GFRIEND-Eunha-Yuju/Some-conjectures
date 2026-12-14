import Mathlib

/-! Rational intervals for multiplicative heights. Each index requests one
approximation. There is no nesting or prescribed rate of convergence. -/

namespace Q476.Algo

open Filter
open scoped Topology

structure RatInterval where
  lower : ℕ → ℚ
  upper : ℕ → ℚ

namespace RatInterval

structure Encloses (a : RatInterval) (x : ℝ) : Prop where
  bounds : ∀ n, (a.lower n : ℝ) ≤ x ∧ x ≤ (a.upper n : ℝ)
  width : Tendsto (fun n => (a.upper n : ℝ) - (a.lower n : ℝ)) atTop (𝓝 0)

variable {a b : RatInterval} {x y : ℝ}

theorem Encloses.lower_tendsto (h : a.Encloses x) :
    Tendsto (fun n => (a.lower n : ℝ)) atTop (𝓝 x) := by
  have center : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  have below : Tendsto (fun n => x - ((a.upper n : ℝ) - (a.lower n : ℝ)))
      atTop (𝓝 x) := by
    simpa only [sub_zero] using center.sub h.width
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le below center ?_ ?_
  · intro n
    change x - ((a.upper n : ℝ) - (a.lower n : ℝ)) ≤ (a.lower n : ℝ)
    linarith only [(h.bounds n).2]
  · exact fun n => (h.bounds n).1

theorem Encloses.upper_tendsto (h : a.Encloses x) :
    Tendsto (fun n => (a.upper n : ℝ)) atTop (𝓝 x) := by
  simpa only [sub_add_cancel, zero_add] using h.width.add h.lower_tendsto

theorem Encloses.of_tendsto
    (bounds : ∀ n, (a.lower n : ℝ) ≤ x ∧ x ≤ (a.upper n : ℝ))
    (lower : Tendsto (fun n => (a.lower n : ℝ)) atTop (𝓝 x))
    (upper : Tendsto (fun n => (a.upper n : ℝ)) atTop (𝓝 x)) :
    a.Encloses x := by
  refine ⟨bounds, ?_⟩
  simpa only [sub_self] using upper.sub lower

def constant (q : ℚ) : RatInterval :=
  ⟨fun _ => q, fun _ => q⟩

theorem constant_encloses (q : ℚ) : (constant q).Encloses (q : ℝ) :=
  Encloses.of_tendsto (fun _ => ⟨le_rfl, le_rfl⟩) tendsto_const_nhds tendsto_const_nhds

def add (a b : RatInterval) : RatInterval :=
  ⟨fun n => a.lower n + b.lower n, fun n => a.upper n + b.upper n⟩

theorem Encloses.add (ha : a.Encloses x) (hb : b.Encloses y) :
    (a.add b).Encloses (x + y) := by
  apply Encloses.of_tendsto
  · intro n
    simp only [RatInterval.add, Rat.cast_add]
    exact ⟨add_le_add (ha.bounds n).1 (hb.bounds n).1,
      add_le_add (ha.bounds n).2 (hb.bounds n).2⟩
  · simpa only [RatInterval.add, Rat.cast_add] using ha.lower_tendsto.add hb.lower_tendsto
  · simpa only [RatInterval.add, Rat.cast_add] using ha.upper_tendsto.add hb.upper_tendsto

def maximum (a b : RatInterval) : RatInterval :=
  ⟨fun n => max (a.lower n) (b.lower n), fun n => max (a.upper n) (b.upper n)⟩

theorem Encloses.maximum (ha : a.Encloses x) (hb : b.Encloses y) :
    (a.maximum b).Encloses (max x y) := by
  apply Encloses.of_tendsto
  · intro n
    simp only [RatInterval.maximum, Rat.cast_max]
    exact ⟨max_le_max (ha.bounds n).1 (hb.bounds n).1,
      max_le_max (ha.bounds n).2 (hb.bounds n).2⟩
  · simpa only [RatInterval.maximum, Rat.cast_max] using ha.lower_tendsto.max hb.lower_tendsto
  · simpa only [RatInterval.maximum, Rat.cast_max] using ha.upper_tendsto.max hb.upper_tendsto

/-- A coarse approximation to a nonnegative factor can have a negative
lower endpoint. Clip each such endpoint before forming the product. -/
def mul (a b : RatInterval) : RatInterval :=
  ⟨fun n => max (a.lower n) 0 * max (b.lower n) 0, fun n => a.upper n * b.upper n⟩

theorem Encloses.mul (ha : a.Encloses x) (hb : b.Encloses y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : (a.mul b).Encloses (x * y) := by
  apply Encloses.of_tendsto
  · intro n
    simp only [RatInterval.mul, Rat.cast_mul, Rat.cast_max, Rat.cast_zero]
    constructor
    · exact mul_le_mul (max_le (ha.bounds n).1 hx) (max_le (hb.bounds n).1 hy)
        (le_max_right _ _) hx
    · exact mul_le_mul (ha.bounds n).2 (hb.bounds n).2 hy (hx.trans (ha.bounds n).2)
  · have zeroLimit : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    simpa only [RatInterval.mul, Rat.cast_mul, Rat.cast_max, Rat.cast_zero,
      max_eq_left hx, max_eq_left hy] using
      (ha.lower_tendsto.max zeroLimit).mul (hb.lower_tendsto.max zeroLimit)
  · simpa only [RatInterval.mul, Rat.cast_mul] using ha.upper_tendsto.mul hb.upper_tendsto

def power (a : RatInterval) : ℕ → RatInterval
  | 0 => constant 1
  | k + 1 => (power a k).mul a

theorem Encloses.power (ha : a.Encloses x) (hx : 0 ≤ x) (k : ℕ) :
    (a.power k).Encloses (x ^ k) := by
  induction k with
  | zero => simpa only [RatInterval.power, pow_zero, Rat.cast_one] using constant_encloses 1
  | succ k ih =>
      rw [RatInterval.power, pow_succ]
      exact ih.mul ha (pow_nonneg hx k) hx

def listProduct {ι : Type*} (f : ι → RatInterval) : List ι → RatInterval
  | [] => constant 1
  | i :: rest => (f i).mul (listProduct f rest)

theorem listProduct_encloses {ι : Type*} (f : ι → RatInterval) (value : ι → ℝ)
    (bounds : ∀ i, (f i).Encloses (value i)) (nonnegative : ∀ i, 0 ≤ value i)
    (indices : List ι) : (listProduct f indices).Encloses (indices.map value).prod := by
  suffices (listProduct f indices).Encloses (indices.map value).prod ∧
      0 ≤ (indices.map value).prod from this.1
  induction indices with
  | nil =>
      simp only [listProduct, List.map_nil, List.prod_nil]
      exact ⟨by simpa only [Rat.cast_one] using constant_encloses 1, zero_le_one⟩
  | cons i rest ih =>
      rw [listProduct, List.map_cons, List.prod_cons]
      exact ⟨(bounds i).mul ih.1 (nonnegative i) ih.2, mul_nonneg (nonnegative i) ih.2⟩

/-- Width below one half suffices even at height one. -/
theorem Encloses.halting {H : ℝ} (bounds : a.Encloses H) (large : 1 ≤ H) :
    ∃ n, a.upper n ≤ 2 * a.lower n := by
  obtain ⟨n, small⟩ := (bounds.width.eventually_lt_const
    (show (0 : ℝ) < 1 / 2 by norm_num)).exists
  change (a.upper n : ℝ) - (a.lower n : ℝ) < 1 / 2 at small
  have doubled : (a.upper n : ℝ) ≤ 2 * (a.lower n : ℝ) := by
    linarith only [large, small, (bounds.bounds n).2]
  exact ⟨n, by exact_mod_cast doubled⟩

/-- Only rational endpoints and comparisons are evaluated. -/
def explicit (a : RatInterval) (halting : ∃ n, a.upper n ≤ 2 * a.lower n) : ℚ :=
  a.upper (Nat.find halting)

theorem explicit_spec (a : RatInterval) (halting : ∃ n, a.upper n ≤ 2 * a.lower n)
    {H : ℝ} (bounds : a.Encloses H) (large : 1 ≤ H) :
    1 ≤ a.explicit halting ∧ H ≤ (a.explicit halting : ℝ) ∧
      (a.explicit halting : ℝ) ≤ 2 * H := by
  unfold explicit
  obtain ⟨lower, upper⟩ := bounds.bounds (Nat.find halting)
  have doubled : (a.upper (Nat.find halting) : ℝ) ≤ 2 * (a.lower (Nat.find halting) : ℝ) := by
    exact_mod_cast Nat.find_spec halting
  refine ⟨?_, upper, ?_⟩
  · exact_mod_cast large.trans upper
  · linarith only [doubled, lower]

def upperBound (a : RatInterval) {H : ℝ} (bounds : a.Encloses H) (large : 1 ≤ H) : ℚ :=
  a.explicit (bounds.halting large)

theorem upperBound_spec (a : RatInterval) {H : ℝ} (bounds : a.Encloses H) (large : 1 ≤ H) :
    1 ≤ a.upperBound bounds large ∧ H ≤ (a.upperBound bounds large : ℝ) ∧
      (a.upperBound bounds large : ℝ) ≤ 2 * H :=
  explicit_spec a (bounds.halting large) bounds large

end RatInterval
end Q476.Algo
