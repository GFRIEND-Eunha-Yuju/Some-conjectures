import Q476.CurveApplications

/-!
# Q476, Section 7. Dilations on the multiplicative group of a number field

The height is Mathlib's logarithmic height over the fixed number field.
Dividing all heights by the field degree leaves every comparison unchanged.
The search uses field operations, equality, and comparisons between heights
of field elements. Over the rationals the comparison uses only integers.
-/

namespace Q476.CurveDilation

open Q476.Algo

variable {K : Type*} [Field K] [NumberField K]

noncomputable def height (z : Kˣ) : ℝ := Height.logHeight₁ (z : K)

theorem northcott (B : ℝ) : Set.Finite {z : Kˣ | height z ≤ B} := by
  exact (NumberField.finite_setOfPred_logHeight₁_le K B).preimage
    (f := (Units.val : Kˣ → K)) Units.val_injective.injOn

theorem square_height (z : Kˣ) : height (z ^ 2) = 2 * height z := by
  change Height.logHeight₁ ((z : K) ^ 2) = 2 * Height.logHeight₁ (z : K)
  rw [Height.logHeight₁_pow, Nat.cast_ofNat]

/-- The full factor two is available for every square divided by a unit. -/
theorem square_div_bound (c z : Kˣ) :
    2 * height z - height c ≤ height (z ^ 2 / c) := by
  have bound : height (z ^ 2 / c * c) ≤ height (z ^ 2 / c) + height c :=
    Height.logHeight₁_mul_le ((z ^ 2 / c : Kˣ) : K) (c : K)
  rw [div_mul_cancel, square_height] at bound
  exact sub_le_iff_le_add.mpr bound

theorem even_bound (z₀ z : Kˣ) :
    3 / 2 * height z - height z₀ ≤ height (z ^ 2 / z₀) := by
  have nonneg : 0 ≤ height z := Height.zero_le_logHeight₁ (z : K)
  linarith only [nonneg, square_div_bound z₀ z]

theorem odd_bound (z₀ α z : Kˣ) :
    3 / 2 * height z - height (z₀ / α) ≤ height (α * z ^ 2 / z₀) := by
  rw [mul_comm α, ← div_div_eq_mul_div]
  exact even_bound (z₀ / α) z

section Search

variable [DecidableEq K]

/-- Squaring both divisors turns the threshold into a maximum of point heights. -/
def thresholdPoints (z₀ α : Kˣ) (target : Finset Kˣ) : Finset Kˣ :=
  insert (z₀ ^ 2) (insert ((z₀ / α) ^ 2) target)

def above (ltHeight : K → K → Bool) (z₀ α : Kˣ) (target : Finset Kˣ) (n : ℕ) : Bool :=
  decide (∀ w ∈ thresholdPoints z₀ α target,
    ltHeight (w : K) ((z₀ * α ^ n : Kˣ) : K) = true)

theorem search_spec (ltHeight : K → K → Bool)
    (correct : ∀ x y, ltHeight x y = true ↔ Height.logHeight₁ x < Height.logHeight₁ y)
    (z₀ α : Kˣ) (target : Finset Kˣ) :
    ((∃ i j : ℕ, i < j ∧ z₀ * α ^ i = z₀ * α ^ j) ∨
      ∃ N, CurveDoubling.block (above ltHeight z₀ α target) N = true) ∧
    (∀ N, CurveDoubling.block (above ltHeight z₀ α target) N = true →
      ∀ n ≥ N, z₀ * α ^ n ∉ target) := by
  have nonempty : (thresholdPoints z₀ α target).Nonempty :=
    Finset.insert_nonempty _ _
  let T := (thresholdPoints z₀ α target).sup' nonempty height
  have test (n : ℕ) : above ltHeight z₀ α target n = true ↔ T < height (z₀ * α ^ n) := by
    unfold T
    rw [Finset.sup'_lt_iff]
    simp only [above, decide_eq_true_eq, correct, height]
  have upper (z : Kˣ) (hz : z ∈ thresholdPoints z₀ α target) : height z ≤ T :=
    Finset.le_sup' height hz
  have threshold : 2 * max (height z₀) (height (z₀ / α)) ≤ T := by
    have left := upper (z₀ ^ 2) (by simp [thresholdPoints])
    have right := upper ((z₀ / α) ^ 2) (by simp [thresholdPoints])
    rw [square_height] at left right
    rcases le_total (height z₀) (height (z₀ / α)) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  constructor
  · rcases CurveDegree.repeat_or_eventually_gt (fun n => z₀ * α ^ n) height northcott T with
      repeated | ⟨M, high⟩
    · exact Or.inl repeated
    · exact Or.inr (CurveDoubling.block_exists _
        ⟨M, fun n hn => (test n).mpr (high n hn)⟩)
  · intro N block n hn hit
    obtain ⟨positive, seed⟩ := (CurveDoubling.block_iff _ N).mp block
    have growth := CurveTranslation.mul_height_bounds height z₀ α
      (height z₀) (height (z₀ / α)) (even_bound z₀) (odd_bound z₀ α)
    have high := CurveDoubling.permanent_escape (fun i => height (z₀ * α ^ i))
      _ T growth threshold positive (fun i hi small => (test i).mp (seed i hi small)) n hn
    exact (not_lt_of_ge (upper (z₀ * α ^ n) (by simp [thresholdPoints, hit]))) high

/-- All real-valued height calculations occur in the proof of `search_spec`. -/
def solve (ltHeight : K → K → Bool)
    (correct : ∀ x y, ltHeight x y = true ↔ Height.logHeight₁ x < Height.logHeight₁ y)
    (z₀ α : Kˣ) (target : Finset Kˣ) :
    {a : List (ℕ × ℕ) // ∀ n : ℕ, Covers a n ↔ z₀ * α ^ n ∈ target} := by
  have spec := search_spec ltHeight correct z₀ α target
  have step : ∀ i j : ℕ, z₀ * α ^ i = z₀ * α ^ j → z₀ * α ^ (i + 1) = z₀ * α ^ (j + 1) := by
    intro i j same
    simp only [pow_succ, ← mul_assoc, same]
  let answer := CurveSearch.solve (fun n => z₀ * α ^ n) (fun z => decide (z ∈ target))
    (CurveDoubling.block (above ltHeight z₀ α target)) step spec.1
    (fun N hN n hn hit => spec.2 N hN n hn (of_decide_eq_true hit))
  exact ⟨answer.val, fun n => (answer.property n).trans (by simp)⟩

end Search

def ratLtHeight (x y : ℚ) : Bool :=
  decide (max x.num.natAbs x.den < max y.num.natAbs y.den)

theorem ratLtHeight_correct (x y : ℚ) :
    ratLtHeight x y = true ↔ Height.logHeight₁ x < Height.logHeight₁ y := by
  have pos (q : ℚ) : 0 < (↑(max q.num.natAbs q.den) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pos_of_ne_zero q.den_nz) (le_max_right _ _))
  rw [ratLtHeight, decide_eq_true_eq, Rat.logHeight₁_eq_log_max, Rat.logHeight₁_eq_log_max,
    Real.log_lt_log_iff (pos x) (pos y), Nat.cast_lt]

/-- The rational case has no external height comparison parameter. -/
def solveRat (z₀ α : ℚˣ) (target : Finset ℚˣ) :
    {a : List (ℕ × ℕ) // ∀ n : ℕ, Covers a n ↔ z₀ * α ^ n ∈ target} :=
  solve ratLtHeight ratLtHeight_correct z₀ α target

end Q476.CurveDilation
