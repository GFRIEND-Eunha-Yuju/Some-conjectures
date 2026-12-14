import Q474.Arithmetic.RecurrencePrime
import Q474.Decision.JointFactors
import Q474.Decision.LaurentUFD

/-! Gather the discarded factors, including the original unit. Their
product divides a power of the time variable, hence has singleton support. -/

open Q474.Arithmetic MonoidAlgebra
open scoped Classical

namespace Q474.Counter
variable {K α : Type} [Field K] [Fintype α]
local notation "Λ" => Multiplicative (α → ℤ)
local notation "R" => MonoidAlgebra (Polynomial K) Λ

theorem time_divisor_single (x : R) (d : ℕ) (h : x ∣ clockElement K α ^ d) :
    ∃ a : Λ, ∃ c : Polynomial K, c ≠ 0 ∧ x = single a c := by
  rw [clockElement, single_pow, one_pow] at h
  have hn : (Polynomial.X : Polynomial K) ^ d ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hx : x ≠ 0 := by
    intro he
    rw [he,zero_dvd_iff,single_eq_zero] at h
    exact hn h
  have hpos : 0 < x.coeff.support.card := Finset.card_pos.mpr
    (Finsupp.support_nonempty_iff.mpr fun he => hx (coeff_eq_zero.mp he))
  have hsmall : ¬ 1 < x.coeff.support.card :=
    fun hg => genuine_not_dvd_single x hg 1 _ hn h
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show x.coeff.support.card = 1 by omega)
  refine ⟨a, x.coeff a, Finsupp.mem_support_iff.mp (by rw [ha]; simp), ?_⟩
  conv => lhs; rw [← sum_coeff_single x, Finsupp.sum, ha, Finset.sum_singleton]

theorem expansion_factors (H : R) (hH : H ≠ 0) :
    ∃ (n : ℕ) (p : Fin n → R) (e : Fin n → ℕ) (a : Λ) (c : Polynomial K),
      c ≠ 0 ∧ (∀ i, Prime (p i)) ∧ (∀ i j, i ≠ j → ¬ Associated (p i) (p j)) ∧
      (∀ i, ¬ p i ∣ clockElement K α) ∧ H = single a c * ∏ i, p i ^ e i := by
  letI := Decision.laurent_polynomial_ufd K α
  obtain ⟨n,p,e,_,u,_,hu,_,hp,hd,_,he,_,_⟩ := Decision.joint_factors hH hH
  let I := Finset.univ.filter fun j => p j ∣ clockElement K α
  let J := Finset.univ.filter fun j => ¬ p j ∣ clockElement K α
  have hu' : u * (∏ j ∈ I, p j ^ e j) ∣ clockElement K α ^ (∑ j ∈ I, e j) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    conv => rhs; rw [← one_mul (∏ j ∈ I, clockElement K α ^ e j)]
    refine mul_dvd_mul hu.dvd (Finset.prod_dvd_prod_of_dvd (s := I) _ _ fun j hj => ?_)
    exact pow_dvd_pow_of_dvd (Finset.mem_filter.mp hj).2 _
  obtain ⟨a,c,hc,hac⟩ := time_divisor_single _ _ hu'
  let f := J.equivFin.symm
  refine ⟨J.card,fun i => p (f i).val,fun i => e (f i).val,a,c,hc,fun _ => hp _,
    fun i j hij => hd _ _ (fun h => hij (f.injective (Subtype.ext h))),
    fun i => (Finset.mem_filter.mp (f i).property).2, ?_⟩
  have hprod : (∏ i, p (f i).val ^ e (f i).val) = ∏ j ∈ J, p j ^ e j := by
    exact (Equiv.prod_comp f (fun j : J => p j.val ^ e j.val)).trans
      (Finset.prod_attach J (fun j => p j ^ e j))
  rw [he, ← hac, hprod, mul_assoc]
  exact congrArg (fun y => u * y)
    (Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i => p i ∣ clockElement K α) (fun i => p i ^ e i)).symm

end Q474.Counter
