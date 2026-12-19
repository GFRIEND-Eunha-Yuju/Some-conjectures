import TestPower60FieldTrace

/-! A common denominator for all conjugates, without a choice of valuation
on the normal closure. The same m-th power bound descends to the trace. -/
noncomputable section
namespace Q478.Power60.FieldTrace
open Function
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 550000

variable {R K E : Type} [CommRing R] [Field K] [Field E] [Algebra R K]
  [Algebra K E] [Module.Finite K E] [Algebra R E] [IsScalarTower R K E]

/-- A common m-th root of the weight clears the poles of *every* conjugate.
No integrality of the weight itself, or separability hypothesis, is needed. -/
theorem integral_weighted_trace {m : ℕ} (hm : 0 < m) (a : K) (t : E)
    (ht : IsIntegral R (algebraMap K E a * t ^ m)) :
    IsIntegral R (a * Algebra.trace K E t ^ m) := by
  by_cases hs : Algebra.IsSeparable K E
  · let Ω := AlgebraicClosure K
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω a) hm
    have hi (σ : E →ₐ[K] Ω) : IsIntegral R (c * σ t) := by
      apply IsIntegral.of_pow hm
      rw [mul_pow, hc]
      simpa only [map_mul, map_pow, AlgHom.commutes] using ht.map σ
    have ht' : IsIntegral R (c * algebraMap K Ω (Algebra.trace K E t)) := by
      rw [trace_eq_sum_embeddings, Finset.mul_sum]
      exact IsIntegral.sum _ fun σ _ => hi σ
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K Ω)
      (IsScalarTower.toAlgHom R K Ω).injective).mp
    change IsIntegral R (algebraMap K Ω _)
    rw [map_mul, map_pow, ← hc, ← mul_pow]
    exact ht'.pow m
  · rw [Algebra.trace_eq_zero_of_not_isSeparable hs, LinearMap.zero_apply,
      zero_pow hm.ne', mul_zero]
    exact isIntegral_zero

/-- Integrally closed descent with a reduced principal denominator. -/
theorem cancel_reduced_pole [IsDomain R] [IsFractionRing R K] [IsIntegrallyClosed R]
    {m : ℕ} (hm : 0 < m) {d : R} (hd : d ≠ 0) (hr : (Ideal.span {d}).IsRadical)
    {z : K} (hz : IsIntegral R ((algebraMap R K d) ^ (m-1) * z ^ m)) :
    ∃ r : R, algebraMap R K r = z := by
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
  have e : (algebraMap R K d * z)^m = algebraMap R K (d * b) := by
    rw [mul_pow, map_mul, hb, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
  have hi : IsIntegral R (algebraMap R K d * z) := by
    apply IsIntegral.of_pow hm
    rw [e]
    exact isIntegral_algebraMap
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hu' : u ^ m = d * b := IsFractionRing.injective R K (by rw [map_pow, hu, e])
  have hu'' : u ∈ Ideal.span {d} := hr (show u ∈ (Ideal.span {d}).radical from
    ⟨m, Ideal.mem_span_singleton.mpr ⟨b,hu'⟩⟩)
  obtain ⟨r,hr'⟩ := Ideal.mem_span_singleton.mp hu''
  refine ⟨r, mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hd) ?_⟩
  rw [← map_mul, ← hr', hu]

#print axioms integral_weighted_trace
#print axioms cancel_reduced_pole
end Q478.Power60.FieldTrace
