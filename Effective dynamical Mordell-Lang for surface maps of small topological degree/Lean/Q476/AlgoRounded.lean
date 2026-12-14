import Mathlib

/-! Integer height comparisons after replacing D h by an upper multiple of log 2. -/

namespace Q476.Algo

variable {X : Type*}

/-- M₀ and C₀ are natural upper bounds for D times the two errors. -/
def threshold (b M₀ C₀ : ℕ) : ℕ :=
  2 * (M₀ + 2 * (4 * b + 2) + (C₀ + 2))

theorem threshold_spec (b M₀ C₀ D : ℕ) (M C : ℝ)
    (hM : (D : ℝ) * M ≤ M₀) (hC : (D : ℝ) * C ≤ C₀) :
    (D : ℝ) * M + 2 * (4 * (b : ℝ) + 2) ≤ (threshold b M₀ C₀ : ℝ) * Real.log 2 ∧
    (D : ℝ) * C + 2 ≤ (threshold b M₀ C₀ : ℝ) * Real.log 2 := by
  have hlog : (1 : ℝ) ≤ 2 * Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith only [h]
  have lower : (M₀ : ℝ) + 2 * (4 * (b : ℝ) + 2) + ((C₀ : ℝ) + 2) ≤
      (threshold b M₀ C₀ : ℝ) * Real.log 2 := by
    unfold threshold
    push_cast
    rw [mul_comm (2 : ℝ) ((M₀ : ℝ) + 2 * (4 * (b : ℝ) + 2) + ((C₀ : ℝ) + 2)),
      mul_assoc _ (2 : ℝ) (Real.log 2)]
    exact le_mul_of_one_le_right (by positivity) hlog
  constructor
  · linarith only [hM, lower, Nat.cast_nonneg (α := ℝ) C₀]
  · linarith only [hC, lower, Nat.cast_nonneg (α := ℝ) M₀, Nat.cast_nonneg (α := ℝ) b]

def integerPoint (x : ℕ → X) (exceptional : X → Bool) (code : X → ℕ)
    (limit i : ℕ) : Bool :=
  !exceptional (x i) && decide (limit < code (x i))

def integerEdge (x : ℕ → X) (code : X → ℕ) (b i : ℕ) : Bool :=
  decide (2 * b * code (x i) < code (x (i+1)))

theorem integerPoint_iff (x : ℕ → X) (exceptional : X → Bool) (code : X → ℕ)
    (limit i : ℕ) :
    integerPoint x exceptional code limit i = true ↔
      ¬ (exceptional (x i) = true) ∧
        (limit : ℝ) * Real.log 2 < (code (x i) : ℝ) * Real.log 2 := by
  rw [mul_lt_mul_iff_left₀ (Real.log_pos (show (1 : ℝ) < 2 by norm_num))]
  simp [integerPoint]

theorem integerEdge_iff (x : ℕ → X) (code : X → ℕ) (b i : ℕ) :
    integerEdge x code b i = true ↔
      2 * (b : ℝ) * ((code (x i) : ℝ) * Real.log 2) <
        (code (x (i+1)) : ℝ) * Real.log 2 := by
  rw [← mul_assoc (2 * (b : ℝ)),
    mul_lt_mul_iff_left₀ (Real.log_pos (show (1 : ℝ) < 2 by norm_num)),
    integerEdge, decide_eq_true_eq]
  norm_cast

end Q476.Algo
