import Q473.HeightBridge.HyperplaneGlue

/-! Linear representatives for the coefficients of a hyperplane section. -/

namespace Q473.Height.LineAtlas

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

variable {k F A : Type} [Field k] [Field F] [Algebra k F]

/-- The principal ideal of the equation 1/H consists of the regular
functions which remain regular after multiplication by H. -/
private theorem equation_zero_iff {R : Subalgebra k F} {H : F} (hH : H ≠ 0)
    (e : R) (he : e.val = 1 / H) (x : R) :
    Ideal.Quotient.mk (Ideal.span ({e} : Set R)) x = 0 ↔ x.val * H ∈ R := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    have hx : x.val = e.val * r.val := congrArg (fun z : R => z.val) hr
    rw [hx, he, mul_right_comm (1 / H) r.val H, div_mul_cancel₀ _ hH, one_mul]
    exact r.property
  · intro h
    refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
    change x.val = e.val * (x.val * H)
    rw [he, mul_left_comm (1 / H) x.val H, div_mul_cancel₀ _ hH, mul_one]

private theorem map_difference_zero {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (x y z : R) (d : ℕ) (h : f x = f y * f z ^ d) :
    f (x - y * z ^ d) = 0 := by
  rw [map_sub, map_mul, map_pow, sub_eq_zero]
  exact h

variable (L : LineAtlas k F A) (σ : ↥L.Hyper)

private theorem chartLift_exists (a : A) :
    ∃ s : L.hyperplaneRing σ a →ₗ[k] ↥(L.chart a), ∀ x,
      Ideal.Quotient.mk (Ideal.span ({L.equation σ a} : Set ↥(L.chart a))) (s x) = x := by
  obtain ⟨s, hs⟩ := (Ideal.Quotient.mkₐ k
    (Ideal.span ({L.equation σ a} : Set ↥(L.chart a)))).toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective k _))
  exact ⟨s, fun x => LinearMap.congr_fun hs x⟩

/-- Choose representatives linearly over the ground field. -/
def chartLift (a : A) : L.hyperplaneRing σ a →ₗ[k] ↥(L.chart a) :=
  (L.chartLift_exists σ a).choose

theorem chartLift_spec (a : A) (x : L.hyperplaneRing σ a) :
    Ideal.Quotient.mk (Ideal.span ({L.equation σ a} : Set ↥(L.chart a)))
      (L.chartLift σ a x) = x :=
  (L.chartLift_exists σ a).choose_spec x

/-- The discrepancy of two lifted coefficients is divisible by the local
hyperplane equation on the full overlap. -/
theorem chartLift_overlap (hσ : σ.val = 1) (d : ℕ)
    (v : ↥(L.hyperplaneSections σ d)) (a b : A) :
    ((L.chartLift σ b (v.val b)).val -
      (L.chartLift σ a (v.val a)).val * (L.H a / L.H b) ^ d) * L.H a ∈ L.overlap a b := by
  have he : (L.overlapEquation σ a b).val = 1 / L.H a := by
    change σ.val / L.H a = _
    rw [hσ]
  apply (equation_zero_iff (L.H_ne a) (L.overlapEquation σ a b) he
    (Subalgebra.inclusion (L.right a b) (L.chartLift σ b (v.val b)) -
      Subalgebra.inclusion (L.left a b) (L.chartLift σ a (v.val a)) *
        L.hyperTransition a b ^ d)).mp
  apply map_difference_zero (Ideal.Quotient.mk (L.overlapIdeal σ a b))
  have hv := v.property a b
  rw [← L.chartLift_spec σ b (v.val b), ← L.chartLift_spec σ a (v.val a)] at hv
  exact hv

theorem chartLift_zero (hσ : σ.val = 1) (a : A) (x : L.hyperplaneRing σ a)
    (h : (L.chartLift σ a x).val * L.H a ∈ L.chart a) : x = 0 := by
  have he : (L.equation σ a).val = 1 / L.H a := by
    change σ.val / L.H a = _
    rw [hσ]
  exact (L.chartLift_spec σ a x).symm.trans
    ((equation_zero_iff (L.H_ne a) (L.equation σ a) he _).mpr h)

end

end Q473.Height.LineAtlas
