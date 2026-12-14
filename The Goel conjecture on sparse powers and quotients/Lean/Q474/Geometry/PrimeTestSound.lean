import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Tactic.Ring

namespace Q474.Geometry
open MvPolynomial
noncomputable section

variable {K σ ι : Type} [Field K]

private theorem clear_inverse_variable
    {B : Type} [CommRing B]
    (f : MvPolynomial (Option σ) K →+* B) (q : MvPolynomial σ K)
    (h : f (rename some q) * f (X none) = 1)
    (P : MvPolynomial (Option σ) K) :
    ∃ (n : ℕ) (a : MvPolynomial σ K),
      f (rename some a) = f (rename some q) ^ n * f P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, by simp⟩
  | add P Q hp hq =>
    obtain ⟨n, a, ha⟩ := hp
    obtain ⟨m, b, hb⟩ := hq
    refine ⟨n + m, q ^ m * a + q ^ n * b, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_add, map_mul, map_mul,
      map_pow, map_pow, ha, hb, map_add, pow_add]
    ring
  | mul_X P i hp =>
    obtain ⟨n, a, ha⟩ := hp
    cases i with
    | some i =>
      refine ⟨n, a * X i, ?_⟩
      rw [map_mul, rename_X, map_mul, ha, map_mul, mul_assoc]
    | none =>
      refine ⟨n + 1, a, ?_⟩
      rw [ha, pow_succ, map_mul]
      calc
        _ = f (rename some q) ^ n * f P * (f (rename some q) * f (X none)) := by
          rw [h, mul_one]
        _ = _ := by ring

theorem prime_of_inverse_contraction
    (J : Ideal (MvPolynomial (Option σ) K)) (q : MvPolynomial σ K)
    (hq : rename some q * X none - 1 ∈ J)
    (hc : (J.comap (rename some : MvPolynomial σ K →ₐ[K] _)).IsPrime) :
    J.IsPrime := by
  let f := Ideal.Quotient.mk J
  have hz : f (rename some q) * f (X none) = 1 := by
    apply sub_eq_zero.mp
    rw [← map_mul, ← map_one f, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
  have cancel (P : MvPolynomial (Option σ) K) (n : ℕ)
      (hn : f (rename some q) ^ n * f P = 0) : P ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f P = 0
    calc
      _ = (f (rename some q) * f (X none)) ^ n * f P := by rw [hz, one_pow, one_mul]
      _ = f (X none) ^ n * (f (rename some q) ^ n * f P) := by rw [mul_pow]; ring
      _ = 0 := by rw [hn, mul_zero]
  refine ⟨fun he => hc.ne_top (by rw [he]; simp), ?_⟩
  intro P Q hpq
  obtain ⟨n, a, ha⟩ := clear_inverse_variable f q hz P
  obtain ⟨m, b, hb⟩ := clear_inverse_variable f q hz Q
  have hab : rename some (a * b) ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f (rename some (a * b)) = 0
    rw [map_mul, map_mul, ha, hb]
    have hzero : f (P * Q) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hpq
    calc
      _ = f (rename some q) ^ (n + m) * f (P * Q) := by rw [pow_add, map_mul]; ring
      _ = 0 := by rw [hzero, mul_zero]
  rcases hc.mem_or_mem (x := a) (y := b) hab with h | h
  · exact Or.inl (cancel P n (ha.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h)))
  · exact Or.inr (cancel Q m (hb.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h)))

theorem prime_test_sound
    (J : Ideal (MvPolynomial (Option σ) K)) (q p : MvPolynomial σ K)
    (g : MvPolynomial ι K →ₐ[K] MvPolynomial (Option σ) K)
    (hq : rename some q * X none - 1 ∈ J)
    (hp : Prime p)
    (hc : J.comap (rename some : MvPolynomial σ K →ₐ[K] _) = Ideal.span {p}) :
    (J.comap g).IsPrime := by
  have hJ := prime_of_inverse_contraction J q hq
    (by rw [hc]; exact (Ideal.span_singleton_prime hp.ne_zero).mpr hp)
  exact Ideal.comap_isPrime g J

end
end Q474.Geometry

