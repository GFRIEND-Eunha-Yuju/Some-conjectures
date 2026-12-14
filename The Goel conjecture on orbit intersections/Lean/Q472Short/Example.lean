import Q472.Sharpness.Equation

/-! The two integral orbits at the end of Section 6. -/

namespace Q472Short.Example

open Q472.Examples.Trace

def leftMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

def companion : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; -1, 3]

def rightMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 0, 1; -1, 3, -1, 3; 0, 0, 0, 1; 0, 0, -1, 3]

theorem left_action (n : ℕ) :
    (leftMatrix ^ n).mulVec ![0, 1, 0, 0] = ![(n : ℤ), 1, 0, 0] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    funext i
    fin_cases i <;> simp [leftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem companion_step (x y : ℤ) :
    companion.mulVec ![x, y] = ![y, -x + 3 * y] := by
  funext i
  fin_cases i <;> simp [companion, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem companion_action (m : ℕ) :
    (companion ^ m).mulVec ![2, 3] =
      ![(traceSeq m : ℤ), (traceSeq (m + 1) : ℤ)] := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, companion_step]
    have h : -(traceSeq m : ℤ) + 3 * (traceSeq (m + 1) : ℤ) =
        (traceSeq (m + 2) : ℤ) := by
      have step : (traceSeq (m + 2) : ℤ) + traceSeq m =
          3 * (traceSeq (m + 1) : ℤ) := by exact_mod_cast trace_add m
      omega
    rw [h]

/-- On every vector in the lower summand the upper block acts by m C^m. -/
theorem block_action (m : ℕ) (v : Fin 2 → ℤ) :
    (rightMatrix ^ m).mulVec ![0, 0, v 0, v 1] =
      ![(m : ℤ) * ((companion ^ m).mulVec v) 0,
        (m : ℤ) * ((companion ^ m).mulVec v) 1,
        ((companion ^ m).mulVec v) 0, ((companion ^ m).mulVec v) 1] := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, pow_succ' companion,
      ← Matrix.mulVec_mulVec]
    generalize (companion ^ m).mulVec v = w
    funext i
    fin_cases i <;>
      simp [rightMatrix, companion, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem right_action (m : ℕ) :
    (rightMatrix ^ m).mulVec ![0, 0, 2, 3] =
      ![(m : ℤ) * traceSeq m, (m : ℤ) * traceSeq (m + 1),
        (traceSeq m : ℤ), (traceSeq (m + 1) : ℤ)] := by
  have h := block_action m ![2, 3]
  rw [companion_action] at h
  exact h

theorem first_eq_iff (n m : ℕ) :
    ((leftMatrix ^ n).mulVec ![0, 1, 0, 0]) 0 =
      ((rightMatrix ^ m).mulVec ![0, 0, 2, 3]) 0 ↔ n = m * traceSeq m := by
  rw [left_action, right_action]
  change (n : ℤ) = (m : ℤ) * traceSeq m ↔ _
  norm_cast

theorem first_eq_scalar {K : Type*} [Field K] [CharZero K]
    (u : K) (hu : u ≠ 0) (hs : u + u⁻¹ = 3) (n m : ℕ) :
    ((leftMatrix ^ n).mulVec ![0, 1, 0, 0]) 0 =
      ((rightMatrix ^ m).mulVec ![0, 0, 2, 3]) 0 ↔
        (n : K) * 1 ^ n = (m : K) * u ^ m + (m : K) * (u⁻¹) ^ m := by
  rw [first_eq_iff, one_pow, mul_one, ← mul_add,
    ← Q472.Sharpness.Equation.trace_formula u hu hs m, ← Nat.cast_mul, Nat.cast_inj]

theorem third_ne (n m : ℕ) :
    ((leftMatrix ^ n).mulVec ![0, 1, 0, 0]) 2 ≠
      ((rightMatrix ^ m).mulVec ![0, 0, 2, 3]) 2 := by
  rw [left_action, right_action]
  change (0 : ℤ) ≠ (traceSeq m : ℤ)
  exact (show (0 : ℤ) < traceSeq m by exact_mod_cast trace_pos m).ne

theorem disjoint_orbits (n m : ℕ) :
    (leftMatrix ^ n).mulVec ![0, 1, 0, 0] ≠
      (rightMatrix ^ m).mulVec ![0, 0, 2, 3] :=
  fun h => third_ne n m (congrFun h 2)

end Q472Short.Example
