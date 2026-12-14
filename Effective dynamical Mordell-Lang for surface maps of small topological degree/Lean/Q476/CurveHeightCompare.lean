import Q476.CurveDilation
import Q476.CurveModels
import Q476.AlgoCode
import Q476.AlgoPlaces

/-!
# Q476. Integer height tests for a dilation over a number field

The integer code gives an upper estimate of the logarithmic height
within two units. The resulting error in the lower bound with slope
3/2 is at most three. Only comparisons of natural numbers are executed.
-/

namespace Q476.CurveHeightCompare

open Q476.Algo Q476.CurveDilation

variable {K : Type*} [Field K] [NumberField K]

/-- The two coordinates are x and 1. Both members of each complex conjugate
pair occur in the enumeration of embeddings. -/
theorem fromPlaces {d : ℕ} (x : Kˣ) (e : Fin d ≃ (K →+* ℂ))
    (sizes : Fin d → Fin 2 → RatInterval)
    (bounds : ∀ i j, (sizes i j).Encloses ‖e i (![(x : K), 1] j)‖)
    (finiteFactor : ℚ)
    (finiteEq : (finiteFactor : ℝ) =
      ∏ᶠ v : NumberField.FinitePlace K, ⨆ j, v (![(x : K), 1] j)) :
    (heightInterval (List.finRange 2) sizes finiteFactor).Encloses
      (Height.mulHeight₁ (x : K)) := by
  rw [Height.mulHeight₁_eq_mulHeight]
  exact heightInterval_mulHeight ![(x : K), 1] (by simp)
    (List.finRange 2) (by simp) e sizes bounds finiteFactor finiteEq

/-- The proof of eventual relative precision supplies termination only. -/
def fromInterval (a : Kˣ → RatInterval)
    (bound : ∀ z, (a z).Encloses (Height.mulHeight₁ (z : K))) (z : Kˣ) : ℕ :=
  heightCode (a z) ((bound z).halting (Height.one_le_mulHeight₁ (z : K)))

noncomputable def rounded (code : Kˣ → ℕ) (z : Kˣ) : ℝ :=
  (code z : ℝ) * Real.log 2

def Accurate (code : Kˣ → ℕ) : Prop :=
  ∀ z, height z ≤ rounded code z ∧ rounded code z ≤ height z + 2

theorem fromInterval_spec (a : Kˣ → RatInterval)
    (bound : ∀ z, (a z).Encloses (Height.mulHeight₁ (z : K))) :
    Accurate (fromInterval a bound) := by
  intro z
  have exp : (a z).Encloses (Real.exp ((↑(1 : ℕ) : ℝ) * height z)) := by
    rw [Nat.cast_one, one_mul, height, Height.logHeight₁_eq_log_mulHeight₁,
      Real.exp_log (Height.mulHeight₁_pos _)]
    exact bound z
  simpa only [rounded, fromInterval, Nat.cast_one, one_mul] using
    heightCode_spec (a z) ((bound z).halting (Height.one_le_mulHeight₁ (z : K)))
      1 (height z) (Height.zero_le_logHeight₁ (z : K)) exp

theorem rounded_northcott (code : Kˣ → ℕ) (accurate : Accurate code) (B : ℝ) :
    Set.Finite {z | rounded code z ≤ B} :=
  (CurveDilation.northcott (K := K) B).subset fun z low => (accurate z).1.trans low

theorem rounded_even (code : Kˣ → ℕ) (accurate : Accurate code) (z₀ z : Kˣ) :
    3 / 2 * rounded code z - (rounded code z₀ + 3) ≤ rounded code (z ^ 2 / z₀) := by
  linarith only [(accurate z).2, (accurate z₀).1, (accurate (z ^ 2 / z₀)).1,
    even_bound z₀ z]

theorem rounded_odd (code : Kˣ → ℕ) (accurate : Accurate code) (z₀ α z : Kˣ) :
    3 / 2 * rounded code z - (rounded code (z₀ / α) + 3) ≤
      rounded code (α * z ^ 2 / z₀) := by
  rw [mul_comm α, ← div_div_eq_mul_div]
  exact rounded_even code accurate (z₀ / α) z

def limit (code : Kˣ → ℕ) (z₀ α : Kˣ) (target : Finset Kˣ) : ℕ :=
  max (2 * max (code z₀) (code (z₀ / α)) + 12) (target.sup code)

def test (code : Kˣ → ℕ) (z₀ α : Kˣ) (target : Finset Kˣ) (n : ℕ) : Bool :=
  decide (limit code z₀ α target < code (z₀ * α ^ n))

private theorem scaled_mono {i j : ℕ} (h : i ≤ j) :
    (i : ℝ) * Real.log 2 ≤ (j : ℝ) * Real.log 2 :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (Real.log_nonneg (by norm_num))

omit [NumberField K] in
theorem limit_spec (code : Kˣ → ℕ) (z₀ α : Kˣ) (target : Finset Kˣ) :
    2 * max (rounded code z₀ + 3) (rounded code (z₀ / α) + 3) ≤
      (limit code z₀ α target : ℝ) * Real.log 2 := by
  have lower : (1 : ℝ) ≤ 2 * Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith only [h]
  have enough (z : Kˣ) (hz : code z ≤ max (code z₀) (code (z₀ / α))) :
      2 * (rounded code z + 3) ≤ (limit code z₀ α target : ℝ) * Real.log 2 := by
    have bound : 2 * code z + 12 ≤ limit code z₀ α target := by
      unfold limit
      omega
    have scaled := scaled_mono bound
    push_cast at scaled
    unfold rounded
    linarith only [scaled, lower]
  rcases le_total (rounded code z₀ + 3) (rounded code (z₀ / α) + 3) with h | h
  · rw [max_eq_right h]
    exact enough _ (le_max_right _ _)
  · rw [max_eq_left h]
    exact enough _ (le_max_left _ _)

variable [DecidableEq K]

/-- A certificate for the existing curve solver, with integer tests. -/
theorem evidence (code : Kˣ → ℕ) (accurate : Accurate code)
    (z₀ α : Kˣ) (target : Finset Kˣ) :
    CurveModels.HeightEvidence (fun n => z₀ * α ^ n)
      (fun z => decide (z ∈ target)) (test code z₀ α target) := by
  refine ⟨rounded code, _, (limit code z₀ α target : ℝ) * Real.log 2,
    rounded_northcott code accurate, ?_, ?_, limit_spec code z₀ α target,
    Or.inr (CurveTranslation.mul_height_bounds (rounded code) z₀ α _ _
      (rounded_even code accurate z₀) (rounded_odd code accurate z₀ α))⟩
  · intro n hit
    have mem : z₀ * α ^ n ∈ target := of_decide_eq_true hit
    exact scaled_mono ((Finset.le_sup (f := code) mem).trans (le_max_right _ _))
  · intro n
    simp only [test, decide_eq_true_eq, rounded,
      mul_lt_mul_iff_left₀ (Real.log_pos (show (1 : ℝ) < 2 by norm_num)), Nat.cast_lt]

def solveWithCode (code : Kˣ → ℕ) (accurate : Accurate code)
    (z₀ α : Kˣ) (target : Finset Kˣ) :
    {a : List (ℕ × ℕ) // ∀ n : ℕ, Covers a n ↔ z₀ * α ^ n ∈ target} := by
  have step : ∀ i j : ℕ, z₀ * α ^ i = z₀ * α ^ j → z₀ * α ^ (i + 1) = z₀ * α ^ (j + 1) := by
    intro i j same
    simp only [pow_succ, ← mul_assoc, same]
  let answer := CurveModels.solveHeight (fun n => z₀ * α ^ n)
    (fun z => decide (z ∈ target)) (test code z₀ α target) step
    (evidence code accurate z₀ α target)
  exact ⟨answer.val, fun n => (answer.property n).trans (by simp)⟩

def solveWithIntervals (a : Kˣ → RatInterval)
    (bound : ∀ z, (a z).Encloses (Height.mulHeight₁ (z : K)))
    (z₀ α : Kˣ) (target : Finset Kˣ) :
    {a : List (ℕ × ℕ) // ∀ n : ℕ, Covers a n ↔ z₀ * α ^ n ∈ target} :=
  solveWithCode (fromInterval a bound) (fromInterval_spec a bound) z₀ α target

/-- A program can supply the two coordinate sizes under each embedding and
the norm of the coordinate ideal. The embeddings and the integral lift are
only witnesses for the correctness of those data. -/
def solveWithIntegralData {d : ℕ} (sizes : Kˣ → Fin d → Fin 2 → RatInterval)
    (norm : Kˣ → ℕ)
    (certified : ∀ z : Kˣ, ∃ (e : Fin d ≃ (K →+* ℂ))
        (y : Fin 2 → NumberField.RingOfIntegers K) (c : K),
      y ≠ 0 ∧ c ≠ 0 ∧ (fun j => (y j : K)) = c • ![(z : K), 1] ∧
      (∀ i j, (sizes z i j).Encloses ‖e i (y j : K)‖) ∧
      norm z = (Ideal.span (Set.range y)).absNorm)
    (z₀ α : Kˣ) (target : Finset Kˣ) :
    {a : List (ℕ × ℕ) // ∀ n : ℕ, Covers a n ↔ z₀ * α ^ n ∈ target} := by
  refine solveWithIntervals
    (fun z => heightInterval (List.finRange 2) (sizes z) (norm z : ℚ)⁻¹) ?_ z₀ α target
  intro z
  obtain ⟨e, y, c, hy, hc, scale, bounds, normEq⟩ := certified z
  have enclosed := heightInterval_integral_encloses ![(z : K), 1] (by simp)
    y hy c hc scale (List.finRange 2) (by simp) e (sizes z) bounds (norm z) normEq
  rw [exp_scaled_normalizedHeight, ← Height.mulHeight₁_eq_mulHeight] at enclosed
  exact enclosed

end Q476.CurveHeightCompare
