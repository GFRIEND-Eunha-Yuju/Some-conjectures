import Q475.Growth
import Q475.Laurent
import Q475.LaurentLinear
import Q475.Ultra

open Filter

namespace Q475

variable {ι : Type} {n r : ℕ}

/-- Evaluation at the germ of a coordinate is the germ of its evaluations. -/
theorem germHom_polynomial_eval (U : Ultrafilter ι) (x : ι → ℂ) (p : Polynomial ℂ) :
    germHom U (fun i => p.eval (x i)) = Polynomial.aeval (germHom U x) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, map_add]
    change germHom U ((fun i => p.eval (x i)) + (fun i => q.eval (x i))) = _
    rw [map_add, hp, hq]
  | monomial d a =>
    simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial]
    change germHom U ((fun _ => a) * x ^ d) = _
    rw [map_mul, germHom_const, map_pow]

/-- One smaller lattice works simultaneously for all minimal relations.
The generators measuring the growth are chosen before the relation. -/
theorem slow_bridge (H : LaurentLog) (U : Ultrafilter ι)
    (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0)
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
  obtain ⟨C, _, hbound⟩ := laurent_support_bound H α hα hi ζ L g hgen u hu j S hS
    (fun v hv => (hp v hv).1) p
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
  refine hslow (v - w) (L.sub_mem (hp v hv).1 (hp w hw).1) ⟨C, ?_⟩
  filter_upwards [hev] with i hi'
  exact hbound (m i) hi'.1 hi'.2 v hv w hw

end Q475
