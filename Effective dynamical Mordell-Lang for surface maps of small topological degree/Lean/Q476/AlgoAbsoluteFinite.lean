import Mathlib

/-! Extension of the coordinate ideal and of the finite factor of the height. -/

namespace Q476.Algo.Absolute

open NumberField

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

/-- The coordinate ideal may be zero and need not be principal. -/
theorem norm_span_map_family {ι : Type*} (x : ι → 𝓞 K) :
    Ideal.absNorm (Ideal.span (Set.range (fun i => algebraMap (𝓞 K) (𝓞 E) (x i)))) =
      (Ideal.absNorm (Ideal.span (Set.range x))) ^ Module.finrank K E := by
  rw [Set.range_comp' (algebraMap (𝓞 K) (𝓞 E)) x,
    ← Ideal.map_span (algebraMap (𝓞 K) (𝓞 E)), Ideal.absNorm_algebraMap,
    IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E]

theorem norm_span_map (x : Fin 2 → 𝓞 K) :
    Ideal.absNorm (Ideal.span (Set.range (fun i => algebraMap (𝓞 K) (𝓞 E) (x i)))) =
      (Ideal.absNorm (Ideal.span (Set.range x))) ^ Module.finrank K E :=
  norm_span_map_family (E := E) x

/-- The product over the finite places scales by the relative degree. -/
theorem finitePlace_prod_map {ι : Type*} [Finite ι] {x : ι → 𝓞 K} (hx : x ≠ 0) :
    (∏ᶠ v : FinitePlace E, ⨆ i, v (algebraMap K E (x i : K))) =
      (∏ᶠ v : FinitePlace K, ⨆ i, v (x i : K)) ^ Module.finrank K E := by
  have mapped : (fun i => algebraMap (𝓞 K) (𝓞 E) (x i)) ≠ 0 := by
    intro zero
    apply hx
    funext i
    exact (map_eq_zero_iff (algebraMap (𝓞 K) (𝓞 E))
      (RingOfIntegers.algebraMap.injective K E)).mp (congrFun zero i)
  have base := NumberField.absNorm_mul_finprod_finitePlace_eq_one hx
  have upstairs := NumberField.absNorm_mul_finprod_finitePlace_eq_one mapped
  rw [norm_span_map_family (E := E) x, Nat.cast_pow] at upstairs
  apply mul_left_cancel₀ (left_ne_zero_of_mul (upstairs.trans_ne one_ne_zero))
  exact upstairs.trans (by rw [← mul_pow, base, one_pow])

end Q476.Algo.Absolute
