import Q474.Arithmetic.EffectiveTrial
import Q474.Decision.LowDegree

/-! Recover the polynomial and the integer sequence from ascending
coefficients and the initial segment of length equal to the degree. -/
namespace Q474.Arithmetic
open Polynomial Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Effective
noncomputable section

theorem effective_variable_polynomial :
    Can (INPUT row : List Rational.Code, getE (coordinatePoly (row.map Rational.decode))) := by
  eff_list_induction c row ih
  · eff_change getE (0 : ℚ[X])
    eff
  · eff_change getE (C (Rational.decode c) + X * coordinatePoly (row.map Rational.decode))
    eff_have : getE (Rational.decode c)
    · unfold Rational.decode Rational.den
      eff
    eff

private theorem variable_next (f : ℚ[X]) (u : ℕ → ℤ) (hf : f ≠ 0) (n : ℕ)
    (h : ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * (u (n + i) : ℚ) = 0) :
    u (n + f.natDegree) =
      (-(∑ i ∈ Finset.range f.natDegree, f.coeff i * (u (n + i) : ℚ)) /
        f.coeff f.natDegree).num := by
  rw [Finset.sum_range_succ] at h
  have he : (u (n + f.natDegree) : ℚ) =
      -(∑ i ∈ Finset.range f.natDegree, f.coeff i * (u (n + i) : ℚ)) /
        f.coeff f.natDegree := by
    apply (eq_div_iff (show f.coeff f.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hf)).mpr
    rw [mul_comm]
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  rw [← he, Rat.num_intCast]

set_option maxHeartbeats 1400000 in
theorem effective_variable_sequence :
    Can (INPUT (f : ℚ[X]) (seed : List ℤ), ALL (u : ℕ → ℤ) (_ : f ≠ 0)
      (_ : seed = (List.range f.natDegree).map u)
      (_ : ∀ n : ℕ, ∑ i ∈ Finset.range (f.natDegree + 1),
        f.coeff i * (u (n + i) : ℚ) = 0), getE u) := by
  eff_intro f seed u hf hs hrec
  eff_have prefixValues : INPUT (n i : ℕ), ALL _ : i < n + f.natDegree, getE (u i)
  · eff_apply can_nat_induction
      (fun n => INPUT i : ℕ, ALL _ : i < n + f.natDegree, getE (u i))
    · eff_intro i hi
      have hlen : i < seed.length := by simpa [hs] using hi
      have he : u i = seed[i] := by simp [hs]
      rw [he]
      eff
    · eff_intro n ih i hi
      eff_cases h : i < n + f.natDegree
      · eff
      · eff_apply ih i h <;> eff
      have he : i = n + f.natDegree := by omega
      rw [he, variable_next f u hf n (hrec n)]
      eff_have : getE (∑ j ∈ Finset.range f.natDegree, f.coeff j * (u (n + j) : ℚ))
      · eff_apply can_finset_sum_on ℕ ℚ (Finset.range f.natDegree)
          (fun j => f.coeff j * (u (n + j) : ℚ))
        · eff
        · eff
        · eff_intro j hj
          eff_have : getE (u (n + j))
          · eff_apply ih (n + j) (Nat.add_lt_add_left (Finset.mem_range.mp hj) n) <;> eff
          eff
      eff
  eff_intro i
  eff_apply prefixValues (i + 1) i (by omega) <;> eff

end
end Q474.Arithmetic
