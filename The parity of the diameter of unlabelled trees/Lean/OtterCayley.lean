import OtterCayleyExist

noncomputable section
open PowerSeries
namespace Walsh.Otter

def cayleyCoeff (k : ℕ) : ℝ :=
  if k = 0 then 0 else (k:ℝ)^(k-1) * Real.exp (-(k:ℝ)) / k.factorial

def cayley := PowerSeries.mk cayleyCoeff

private lemma shift (F : PowerSeries ℝ) (n : ℕ) :
    coeff (n+1) (F * X) = coeff n F := by
  simp

private lemma euler (F : PowerSeries ℝ) (n : ℕ) :
    coeff n (d⁄dX F * X) = coeff n F * n := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n => rw [shift, coeff_derivative]; simp

variable {F : PowerSeries ℝ}

private lemma ode (h0 : constantCoeff F = 0)
    (h : F = C (Real.exp (-1)) * X * PowerSeries.subst F (PowerSeries.exp ℝ)) :
    d⁄dX F * X = F + F * (d⁄dX F * X) := by
  have hd := congrArg (fun y : PowerSeries ℝ => d⁄dX y) h
  change d⁄dX F = d⁄dX (C (Real.exp (-1)) * X * PowerSeries.subst F (PowerSeries.exp ℝ)) at hd
  rw [Derivation.leibniz, Derivation.leibniz,
    derivative_subst (HasSubst.of_constantCoeff_zero' h0), derivative_exp,
    derivative_X, derivative_C] at hd
  simp only [smul_eq_mul] at hd
  calc
    _ = (C (Real.exp (-1)) * X * PowerSeries.subst F (PowerSeries.exp ℝ)) +
        (C (Real.exp (-1)) * X * PowerSeries.subst F (PowerSeries.exp ℝ)) *
        (d⁄dX F * X) := by linear_combination X * hd
    _ = _ := by rw [← h]

private lemma step (hd : d⁄dX F * X = F + F * (d⁄dX F * X))
    (n k : ℕ) (hk : 0 < k) :
    ((n:ℝ)-k) * (k+1) * coeff n (F^k) = (n:ℝ)*k*coeff n (F^(k+1)) := by
  have h : C ((k:ℝ)+1) * (d⁄dX (F^k) * X) =
      C ((k:ℝ)+1) * (C (k:ℝ) * F^k) + C (k:ℝ) * (d⁄dX (F^(k+1)) * X) := by
    rw [Derivation.leibniz_pow, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one, map_add, map_natCast, map_one]
    have h' : F^(k-1) * F = F^k := by rw [← pow_succ, Nat.sub_add_cancel hk]
    linear_combination (k:PowerSeries ℝ) * ((k:PowerSeries ℝ)+1) * F^(k-1) * hd +
      (k:PowerSeries ℝ) * ((k:PowerSeries ℝ)+1) * (1 + d⁄dX F * X) * h'
  have h' := congrArg (coeff n) h
  rw [map_add (coeff n), coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul, euler, euler] at h'
  linarith

private lemma diag (h0 : constantCoeff F = 0) (n : ℕ) :
    coeff n (F^n) = (coeff 1 F)^n := by
  obtain ⟨G, rfl⟩ := X_dvd_iff.mpr h0
  rw [mul_comm X, mul_pow]
  have hh := coeff_mul_X_pow (G^n) n 0
  rw [zero_add] at hh
  rw [hh, coeff_zero_eq_constantCoeff, map_pow]
  simp

private lemma solve (hd : d⁄dX F * X = F + F * (d⁄dX F * X))
    (n j : ℕ) (hj : j < n) :
    coeff n (F^(n-j)) * (j.factorial:ℝ) * n =
      (↑(n-j):ℝ) * (n:ℝ)^j * coeff n (F^n) := by
  induction j with
  | zero => simp [mul_comm]
  | succ j ih =>
    specialize ih (by omega)
    have hs := step hd n (n-(j+1)) (by omega)
    rw [show n-(j+1)+1 = n-j by omega] at hs
    have he : (↑(n-j):ℝ) = ↑(n-(j+1)) + (1:ℝ) := by
      exact_mod_cast (show n-j = n-(j+1)+1 by omega)
    have he' : (n:ℝ) - ↑(n-(j+1)) = j+1 := by
      rw [Nat.cast_sub (by omega : j+1 ≤ n)]; push_cast; ring
    rw [he'] at hs
    rw [he] at ih
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    apply mul_left_cancel₀ (show (↑(n-(j+1)):ℝ)+1 ≠ 0 by positivity)
    linear_combination (j.factorial:ℝ) * n * hs + (↑(n-(j+1)):ℝ) * n * ih

private lemma identify (h0 : constantCoeff F = 0)
    (h : F = C (Real.exp (-1)) * X * PowerSeries.subst F (PowerSeries.exp ℝ)) :
    F = cayley := by
  have h1 : coeff 1 F = Real.exp (-1) := by
    calc
      _ = coeff 1 ((C (Real.exp (-1)) * PowerSeries.subst F (PowerSeries.exp ℝ)) * X) :=
        congrArg (coeff 1) (h.trans (by ring))
      _ = _ := by
        rw [show (1:ℕ) = 0+1 by rfl, shift _ 0, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_C]
        apply mul_right_eq_self₀.mpr
        left
        change MvPowerSeries.constantCoeff (PowerSeries.subst F (PowerSeries.exp ℝ)) = _
        rw [
          constantCoeff_subst_of_constantCoeff_zero h0]
        simp
  ext n
  rw [cayley, coeff_mk, cayleyCoeff]
  by_cases hn : n = 0
  · simp [hn, coeff_zero_eq_constantCoeff, h0]
  rw [ite_eq_right hn]
  have hs := solve (ode h0 h) n (n-1) (by omega)
  rw [show n-(n-1) = 1 by omega, pow_one, Nat.cast_one, one_mul, diag h0, h1,
    ← Real.exp_nat_mul, mul_neg_one] at hs
  apply (eq_div_iff (by positivity : (n.factorial:ℝ) ≠ 0)).mpr
  calc
    _ = coeff n F * ((n-1).factorial:ℝ) * n := by
      have hf : n.factorial = n * (n-1).factorial := by
        cases n with
        | zero => contradiction
        | succ n => exact Nat.factorial_succ _
      rw [hf, Nat.cast_mul]; ring
    _ = _ := hs

private lemma unroot_aux (h0 : constantCoeff F = 0)
    (h : F = C (Real.exp (-1)) * X * PowerSeries.subst F (PowerSeries.exp ℝ))
    (n : ℕ) : coeff n (F - C (1/2) * F^2) = coeff n F / n := by
  by_cases hn : n = 0
  · simp [hn, coeff_zero_eq_constantCoeff, h0]
  apply (eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mpr
  rw [map_sub, coeff_C_mul]
  have hs := step (ode h0 h) n 1 (by decide)
  norm_num at hs
  linarith

theorem cayley_eq : cayley = C (Real.exp (-1)) * X * PowerSeries.subst cayley (PowerSeries.exp ℝ) := by
  obtain ⟨F,h0,h⟩ := cayley_exists
  rw [← identify h0 h]
  exact h

theorem cayley_unroot (n : ℕ) : coeff n (cayley - C (1/2) * cayley^2) = cayleyCoeff n / n := by
  obtain ⟨F,h0,h⟩ := cayley_exists
  have t := unroot_aux h0 h n
  rw [identify h0 h] at t
  exact t.trans (by rw [cayley, coeff_mk])
end Walsh.Otter




