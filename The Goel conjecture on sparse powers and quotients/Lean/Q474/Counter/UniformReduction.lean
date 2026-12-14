import Q474.Counter.BoundaryPrimes
import Q474.Counter.FieldCertificate

/-! Spread a field-valued implication to all finite places away from one
integer, uniformly in the coordinates. Only the coefficients of the
equations and the ideal membership identity enter the integer. -/

open OAI.NumberTheory.Transcendence.Arith Finset
open scoped NumberField Classical

namespace Q474.Counter
variable {k K σ ι : Type} [Field k] [Field K] [NumberField K]

theorem eval_integral (v : FinPlace K) (r : k →+* K) (u : σ → K)
    (hu : ∀ i, v.valuation K (u i) ≤ 1) (p : MvPolynomial σ k)
    (hp : ∀ i, v.valuation K (r (p.coeff i)) ≤ 1) :
    v.valuation K (p.eval₂ r u) ≤ 1 := by
  rw [MvPolynomial.eval₂_eq]
  apply (v.valuation K).map_sum_le
  intro d _
  rw [map_mul, map_prod]
  exact (mul_le_of_le_one_left zero_le (hp d)).trans
    (prod_le_one₀ (fun _ _ => zero_le) fun i _ => by
      rw [map_pow]
      exact pow_le_one₀ zero_le (hu i))

theorem reduction_of_power_identity [Fintype ι] (v : FinPlace K) (r : k →+* K)
    (u : σ → K) (hu : ∀ i, v.valuation K (u i) ≤ 1)
    (p a : ι → MvPolynomial σ k) (f : MvPolynomial σ k) (d : ℕ)
    (hid : ∑ i, a i * p i = f ^ d)
    (ha : ∀ i j, v.valuation K (r ((a i).coeff j)) ≤ 1)
    (hp : ∀ i, v.valuation K ((p i).eval₂ r u) < 1) :
    v.valuation K (f.eval₂ r u) < 1 := by
  have he := congrArg (MvPolynomial.eval₂Hom r u) hid
  rw [map_sum, map_pow] at he
  have hlt : v.valuation K ((MvPolynomial.eval₂Hom r u f) ^ d) < 1 := by
    rw [← he]
    apply (v.valuation K).map_sum_lt one_ne_zero
    intro i _
    rw [map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (eval_integral v r u hu (a i) (ha i)))
      (hp i)
  rw [map_pow] at hlt
  exact lt_of_not_ge fun h => hlt.not_ge (one_le_pow₀ h)

theorem coefficient_denominator [Finite ι] (r : k →+* K) (p : ι → MvPolynomial σ k) :
    ∃ D : ℕ, 0 < D ∧ ∀ v : FinPlace K, v.valuation K (D : K) = 1 →
      ∀ i j, v.valuation K (r ((p i).coeff j)) ≤ 1 := by
  let y : (Σ i, ↥(p i).support) → K := fun t => r ((p t.1).coeff t.2.val)
  obtain ⟨D,hD,h⟩ := finite_tests y
  refine ⟨D,hD,?_⟩
  intro v hv i j
  by_cases hj : (p i).coeff j = 0
  · simp [hj]
  apply (v.abv_le_one_iff _).mp
  exact (h v hv ⟨i,j,MvPolynomial.mem_support_iff.mpr hj⟩ ((map_ne_zero r).mpr hj)).le

theorem uniform_reduction [Fintype ι] (r : k →+* K)
    (p : ι → MvPolynomial σ k) (f : MvPolynomial σ k)
    (h : ∀ (F : Type) [Field F] (e : k →+* F) (x : σ → F),
      (∀ i, (p i).eval₂ e x = 0) → f.eval₂ e x = 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ v : FinPlace K, v.valuation K (D : K) = 1 →
      (∀ i j, v.valuation K (r ((p i).coeff j)) ≤ 1) ∧
      ∀ u : σ → K, (∀ j, v.valuation K (u j) ≤ 1) →
        (∀ i, v.valuation K ((p i).eval₂ r u) < 1) → v.valuation K (f.eval₂ r u) < 1 := by
  obtain ⟨d,a,hid⟩ := poly_identity_of_fields p f h
  obtain ⟨D,hD,hc⟩ := coefficient_denominator r (Sum.elim p a)
  refine ⟨D,hD,?_⟩
  intro v hv
  exact ⟨fun i => hc v hv (.inl i), fun u hu =>
    reduction_of_power_identity v r u hu p a f d hid (fun i => hc v hv (.inr i))⟩

end Q474.Counter
