import Q475.AlgebraicRows
import Q475.SlowBridge

open Filter
namespace Q475

/-- For constant polynomials a minimal relation would give a bounded
nonzero row difference, contradicting divergence along the ultrafilter. -/
theorem AlgebraicSupport.linear {ι : Type} {n r : ℕ} (H : AlgebraicSupport)
    (U : Ultrafilter ι) (χ : (Fin n → ℤ) → Ultra U)
    (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0) (ha : ∀ t, IsAlgebraic ℚ (α t))
    (hi : ∀ z : Fin r → ℤ, (∏ t, α t ^ z t) = 1 → ∀ t, z t = 0)
    (ζ : (Fin n → ℤ) → ℂ)
    (hdiv : ∀ v, v ≠ 0 → Tendsto (fun i => ‖m i v‖) (U : Filter ι) atTop)
    (hformula : ∀ v, χ v = germHom U (fun i => ζ v * ∏ t, α t ^ (m i v t)))
    (h0 : χ 0 = 1) (hne : ∀ v, χ v ≠ 0) :
    ∀ (S : Finset (Fin n → ℤ)) (p : (Fin n → ℤ) → ℂ),
      (∃ u ∈ S, p u ≠ 0) → ∑ u ∈ S, algebraMap ℂ (Ultra U) (p u) * χ u ≠ 0 := by
  classical
  rintro S p ⟨u, hu, hp⟩ he
  have hterm : algebraMap ℂ (Ultra U) (p u) * χ u ≠ 0 := by
    refine mul_ne_zero ((map_ne_zero_iff _ (algebraMap ℂ (Ultra U)).injective).mpr hp) ?_
    by_cases h : u = 0
    · rw [h, h0]
      exact one_ne_zero
    · exact hne u
  obtain ⟨T, hT, hsum, hmin, v, hv, w, hw, hvw⟩ :=
    laurent_minimal (fun a => algebraMap ℂ (Ultra U) (p a) * χ a) S ⟨u, hu, hterm⟩ he
  let f := fun (a : Fin n → ℤ) (i : ι) => p a * (ζ a * ∏ t, α t ^ (m i a t))
  have hf (a : Fin n → ℤ) : germHom U (f a) = algebraMap ℂ (Ultra U) (p a) * χ a := by
    rw [hformula]
    rfl
  have hev := laurent_eventually_minimal U f T
    (by simpa only [hf] using hsum)
    (by simpa only [hf] using hmin)
  obtain ⟨C, _, hbound⟩ := H.on_finset α hα ha hi ζ T (fun a => Polynomial.C (p a))
  have eventual := (hdiv (v - w) (sub_ne_zero.mpr hvw)).eventually
    (eventually_gt_atTop (C * Real.log (2 + ‖(0 : ℤ)‖)))
  obtain ⟨i, hrel, hlarge⟩ := (hev.and eventual).exists
  apply hlarge.not_ge
  exact hbound 0 (m i) (by simpa only [Polynomial.eval_C] using hrel.1)
    (by simpa only [Polynomial.eval_C] using hrel.2) v hv w hw

variable {ι : Type} {n r : ℕ}

/-- Apply the bound for algebraic generators on the finite support of
each relation and transfer to the one smaller lattice from slow growth. -/
theorem AlgebraicSupport.slow (H : AlgebraicSupport) (U : Ultrafilter ι)
    (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0)
    (ha : ∀ t, IsAlgebraic ℚ (α t))
    (hi : ∀ z : Fin r → ℤ, (∏ t, α t ^ z t) = 1 → ∀ t, z t = 0)
    (ζ : (Fin n → ℤ) → ℂ) (χ : (Fin n → ℤ) → Ultra U)
    (hdiv : ∀ v, v ≠ 0 → Tendsto (fun i => ‖m i v‖) (U : Filter ι) atTop)
    (hformula : ∀ v, χ v = germHom U (fun i => ζ v * ∏ t, α t ^ (m i v t))) :
    ∀ L : Submodule ℤ (Fin n → ℤ), L ≠ ⊥ →
      ∃ K : Submodule ℤ (Fin n → ℤ), K ≤ L ∧ Module.finrank ℤ K < Module.finrank ℤ L ∧
        ∀ u ∈ L, ∀ j : Fin r, ¬ IsAlgebraic ℂ (germHom U (fun i => (m i u j : ℂ))) →
        ∀ (S : Finset (Fin n → ℤ)) (p : (Fin n → ℤ) → Polynomial ℂ), S.Nonempty →
          (∀ v ∈ S, v ∈ L ∧ p v ≠ 0) →
          (∑ v ∈ S, Polynomial.aeval (germHom U (fun i => (m i u j : ℂ))) (p v) * χ v) = 0 →
          (∀ R : Finset (Fin n → ℤ), R ⊂ S → R.Nonempty →
            (∑ v ∈ R, Polynomial.aeval (germHom U (fun i => (m i u j : ℂ))) (p v) * χ v) ≠ 0) →
          ∀ v ∈ S, ∀ w ∈ S, v - w ∈ K := by
  classical
  intro L hL
  obtain ⟨s, g, K, hg, hspan, hKL, hrank, _, _, hslow⟩ :=
    slow_growth U m L hL (fun v _ => hdiv v)
  have hgen : L = Submodule.span ℤ (Set.range g) := by
    apply le_antisymm
    · intro v hv
      obtain ⟨a, ha⟩ := hspan v hv
      rw [ha]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
    · apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact hg k
  refine ⟨K, hKL, hrank, ?_⟩
  intro u hu j _ S p hS hp he hmin
  obtain ⟨C, hC, hbound⟩ := H.on_finset α hα ha hi ζ S p
  obtain ⟨A, _, hscale⟩ := row_log_scale L g hgen u hu j
  let x : ι → ℂ := fun i => (m i u j : ℂ)
  let f : (Fin n → ℤ) → ι → ℂ := fun v i =>
    (p v).eval (x i) * (ζ v * ∏ t, α t ^ (m i v t))
  have hsum (R : Finset (Fin n → ℤ)) :
      (∑ v ∈ R, germHom U (f v)) =
        ∑ v ∈ R, Polynomial.aeval (germHom U x) (p v) * χ v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    change germHom U ((fun i => (p v).eval (x i)) *
      (fun i => ζ v * ∏ t, α t ^ (m i v t))) = _
    rw [map_mul, germHom_polynomial_eval, hformula]
  have hev := laurent_eventually_minimal U f S ((hsum S).trans he)
    (fun R hR hne hz => hmin R hR hne ((hsum R).symm.trans hz))
  intro v hv w hw
  refine hslow (v - w) (L.sub_mem (hp v hv).1 (hp w hw).1) ⟨C * A, ?_⟩
  filter_upwards [hev] with i hi'
  rw [mul_assoc]
  exact (hbound (m i u j) (m i) hi'.1 hi'.2 v hv w hw).trans
    (mul_le_mul_of_nonneg_left (hscale (m i)) hC)

end Q475
