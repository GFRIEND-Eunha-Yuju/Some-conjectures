import Mathlib
/-!
The composition law used for rooted Pólya trees. We derive the exponential
addition formula from the formal chain rule and compare the two solutions
coefficient by coefficient.
-/

open PowerSeries

namespace Walsh.Otter

private theorem linear_ode_unique (A B K : PowerSeries ℝ)
    (ha : derivative A = A * K) (hb : derivative B = B * K)
    (h : constantCoeff A = constantCoeff B) : A = B := by
  refine PowerSeries.ext fun n => ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h
    | succ n =>
      have e : coeff n (A * K) = coeff n (B * K) := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun ij hij => ?_
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        rw [ih ij.1 (by omega)]
      rw [← ha, ← hb, coeff_derivative, coeff_derivative] at e
      exact mul_right_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0) e

private theorem exp_add_subst (R H : PowerSeries ℝ)
    (hR : constantCoeff R = 0) (hH : constantCoeff H = 0) :
    subst (R+H) (exp ℝ) = subst R (exp ℝ) * subst H (exp ℝ) := by
  have hRH : constantCoeff (R+H) = 0 := by simp [hR, hH]
  refine linear_ode_unique _ _ (derivative R + derivative H) ?_ ?_ ?_
  · rw [derivative_subst (HasSubst.of_constantCoeff_zero' hRH), derivative_exp, map_add]
  · rw [Derivation.leibniz, derivative_subst (HasSubst.of_constantCoeff_zero' hR),
      derivative_subst (HasSubst.of_constantCoeff_zero' hH), derivative_exp]
    simp only [smul_eq_mul]
    ring
  · rw [map_mul]
    have h1 (F : PowerSeries ℝ) (hF : constantCoeff F = 0) :
        constantCoeff (subst F (exp ℝ)) = 1 := by
      change MvPowerSeries.constantCoeff (subst F (exp ℝ)) = 1
      rw [constantCoeff_subst_of_constantCoeff_zero hF, constantCoeff_exp, map_one]
    rw [h1 _ hRH, h1 _ hR, h1 _ hH, one_mul]

private theorem subst_coeff_congr {A B : PowerSeries ℝ}
    (ha : HasSubst A) (hb : HasSubst B) (F : PowerSeries ℝ)
    (n : ℕ) (ih : ∀ j < n, coeff j A = coeff j B) :
    ∀ j < n, coeff j (subst A F) = coeff j (subst B F) := by
  have pw (d : ℕ) : ∀ j < n, coeff j (A ^ d) = coeff j (B ^ d) := by
    induction d with
    | zero => simp
    | succ d hd =>
      intro j hj
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      rw [hd ij.1 (by omega), ih ij.2 (by omega)]
  intro j hj
  rw [coeff_subst' ha, coeff_subst' hb]
  exact finsum_congr fun d => by rw [pw d j hj]

private theorem unique_x_exp (A B K : PowerSeries ℝ)
    (ha : A = X * (K * subst A (exp ℝ)))
    (hb : B = X * (K * subst B (exp ℝ))) : A = B := by
  have hA : constantCoeff A = 0 := by rw [ha, map_mul, constantCoeff_X, zero_mul]
  have hB : constantCoeff B = 0 := by rw [hb, map_mul, constantCoeff_X, zero_mul]
  refine PowerSeries.ext fun n => ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [ha, hb]
    cases n with
    | zero => rw [coeff_zero_X_mul, coeff_zero_X_mul]
    | succ n =>
      rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      rw [subst_coeff_congr (HasSubst.of_constantCoeff_zero' hA)
        (HasSubst.of_constantCoeff_zero' hB) (exp ℝ) _ ih ij.2 (by omega)]

theorem rooted_subst_aux (T : PowerSeries ℝ)
    (hT : T = C (Real.exp (-1)) * X * subst T (exp ℝ))
    (R H : PowerSeries ℝ) (ρ : ℝ) (hR : coeff 0 R = 0) (hH : coeff 0 H = 0)
    (he : R = C ρ * X * subst (R + H) (exp ℝ)) :
    R = subst (C (ρ * Real.exp 1) * X * subst H (exp ℝ)) T := by
  rw [coeff_zero_eq_constantCoeff] at hR hH
  let P : PowerSeries ℝ := C (ρ * Real.exp 1) * X * subst H (exp ℝ)
  have hp : HasSubst P := HasSubst.of_constantCoeff_zero' (by simp [P])
  have ht : HasSubst T := HasSubst.of_constantCoeff_zero' (by rw [hT]; simp)
  refine unique_x_exp R (subst P T) (C ρ * subst H (exp ℝ)) ?_ ?_
  · rw [exp_add_subst R H hR hH] at he
    conv => lhs; rw [he]
    ring
  · conv => lhs; rw [hT]
    rw [subst_mul hp, subst_mul hp, subst_X hp, subst_C, subst_comp_subst_apply ht hp]
    change C (Real.exp (-1)) * P * subst (subst P T) (exp ℝ) = _
    have h : C (Real.exp (-1)) * C (ρ * Real.exp 1) = C ρ := by
      rw [← map_mul, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    dsimp only [P]
    rw [← mul_assoc (C (Real.exp (-1))), ← mul_assoc (C (Real.exp (-1))), h]
    ring

end Walsh.Otter
