import Mathlib

/-! Moving between an integral basis and its rational scalar extension. -/

namespace Q476.Growth

open NumberField

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

/-- Integral vectors whose rational coordinates on every integer are integral
form a basis of the ring of integers. -/
theorem lift_integral_basis (b : Module.Basis (Fin r) ℚ K)
    (hint : ∀ i, IsIntegral ℤ (b i))
    (hcoord : ∀ x : 𝓞 K, ∀ i, ∃ z : ℤ, b.repr (x : K) i = z) :
    ∃ t : Module.Basis (Fin r) ℤ (𝓞 K), ∀ i, (t i : K) = b i := by
  let v : Fin r → 𝓞 K := fun i => ⟨b i, hint i⟩
  have independent : LinearIndependent ℤ v := by
    apply LinearIndependent.of_comp (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap
    change LinearIndependent ℤ (fun i => b i)
    exact b.linearIndependent.restrict_scalars' ℤ
  have spans : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro x _
    choose z hz using hcoord x
    have expansion : ∑ i, z i • v i = x := by
      apply RingOfIntegers.ext
      change algebraMap (𝓞 K) K (∑ i, z i • v i) = (x : K)
      rw [map_sum]
      refine Eq.trans ?_ (b.sum_repr (x : K))
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hz i, Int.cast_smul_eq_zsmul]
      exact map_zsmul (algebraMap (𝓞 K) K) (z i) (v i)
    rw [← expansion]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  refine ⟨Module.Basis.mk independent spans, fun i => ?_⟩
  exact congrArg (algebraMap (𝓞 K) K) (Module.Basis.mk_apply independent spans i)

/-- Localising an integral basis recovers a rational basis with integral
coordinates on the entire ring of integers. -/
theorem extend_integral_basis (t : Module.Basis (Fin r) ℤ (𝓞 K)) :
    ∃ b : Module.Basis (Fin r) ℚ K, (∀ i, (t i : K) = b i) ∧
      (∀ i, IsIntegral ℤ (b i)) ∧
      (∀ x : 𝓞 K, ∀ i, ∃ z : ℤ, b.repr (x : K) i = z) := by
  refine ⟨Module.Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) K t, ?_, ?_, ?_⟩
  · intro i
    exact (Module.Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) K t i).symm
  · intro i
    rw [Module.Basis.localizationLocalization_apply]
    exact (t i).isIntegral_coe
  · intro x i
    refine ⟨t.repr x i, ?_⟩
    exact Module.Basis.localizationLocalization_repr_algebraMap ℚ (nonZeroDivisors ℤ) K t x i

end Q476.Growth
