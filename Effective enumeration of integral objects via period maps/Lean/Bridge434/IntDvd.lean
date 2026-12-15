import Mathlib

open NumberField

namespace Q478.External

theorem integer_mem_iff {E : Type} [Field E] [NumberField E]
    (d : ℕ) (hd : 0 < d) (x : 𝓞 E) :
    x ∈ Ideal.span {(d : 𝓞 E)} ↔ IsIntegral ℤ ((x : E) / (d : E)) := by
  have hn : (d : E) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    change IsIntegral ℤ (algebraMap (𝓞 E) E ((d : 𝓞 E) * y) / (d : E))
    rw [map_mul, map_natCast, mul_comm, mul_div_cancel_right₀ _ hn]
    exact y.isIntegral_coe
  · intro h
    let y : 𝓞 E := ⟨(x : E) / (d : E), h⟩
    have hy : algebraMap (𝓞 E) E y = (x : E) / (d : E) := rfl
    refine ⟨y, ?_⟩
    apply RingOfIntegers.ext
    change (x : E) = algebraMap (𝓞 E) E ((d : 𝓞 E) * y)
    rw [map_mul, map_natCast, hy, mul_div_cancel₀ _ hn]

theorem integer_congr_iff {E : Type} [Field E] [NumberField E]
    (d : ℕ) (hd : 0 < d) (x y : 𝓞 E) :
    Ideal.Quotient.mk (Ideal.span {(d : 𝓞 E)}) x =
      Ideal.Quotient.mk (Ideal.span {(d : 𝓞 E)}) y ↔
      IsIntegral ℤ (((x : E) - (y : E)) / (d : E)) := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, integer_mem_iff d hd]
  simp only [RingOfIntegers.coe_eq_algebraMap, map_sub]

#print axioms integer_mem_iff
#print axioms integer_congr_iff

end Q478.External
