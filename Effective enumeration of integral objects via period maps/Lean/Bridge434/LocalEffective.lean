import IntLocalTest
import IntClear
import LocalResidue
import InertiaLocal

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Effective Bridge434.Inertia
open scoped NumberField

namespace Q478.External

set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 1000

theorem integralAt_residue_iff {E : Type} [Field E] [NumberField E]
    (w : Ideal (𝓞 E)) (x : E) (a d : 𝓞 E) (hd : d ∈ w)
    (hne : algebraMap (𝓞 E) E d ≠ 0)
    (hx : algebraMap (𝓞 E) E d * x = algebraMap (𝓞 E) E a) :
    integralAt w x ↔ ∃ t : 𝓞 E ⧸ Ideal.span {d},
      t ∉ Ideal.map (Ideal.Quotient.mk (Ideal.span {d})) w ∧
      t * Ideal.Quotient.mk (Ideal.span {d}) a = 0 := by
  rw [← residue_clear_iff w a d hd]
  constructor
  · rintro ⟨s, hs, b, hb⟩
    refine ⟨s, hs, b, IsFractionRing.injective (𝓞 E) E ?_⟩
    rw [map_mul, map_mul, ← hx, ← hb, mul_left_comm]
  · rintro ⟨s, hs, b, hb⟩
    refine ⟨s, hs, b, mul_left_cancel₀ hne ?_⟩
    rw [mul_left_comm, hx, ← map_mul, hb, map_mul]

/-- The prime is supplied by membership in its image modulo the denominator. -/
theorem can_integralAt_cleared :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E],
      nfData E ⟶ₑ INPUT d : ℕ, ALL (_ : 0 < d), INPUT a : 𝓞 E,
      ALL (w : Ideal (𝓞 E)) (_ : (d : 𝓞 E) ∈ w)
        (x : E) (_ : (d : E) * x = (a : E)),
      (INPUT t : 𝓞 E ⧸ Ideal.span {(d : 𝓞 E)},
        getE (t ∈ Ideal.map (Ideal.Quotient.mk (Ideal.span {(d : 𝓞 E)})) w)) ⟶ₑ
      getE (integralAt w x)) := by
  eff_intro E _ h d hd a w hw x hx hm
  rw [integralAt_residue_iff w x a (d : 𝓞 E) hw
    (by rw [map_natCast]; exact Nat.cast_ne_zero.mpr hd.ne')
    (by rw [map_natCast]; exact hx)]
  eff_apply can_int_local_test E d hd a
    (Ideal.map (Ideal.Quotient.mk (Ideal.span {(d : 𝓞 E)})) w) <;> eff

theorem can_abv_cleared :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E],
      nfData E ⟶ₑ INPUT d : ℕ, ALL (_ : 0 < d), INPUT a : 𝓞 E,
      ALL (v : FinPlace E) (_ : (d : 𝓞 E) ∈ v.asIdeal)
        (x : E) (_ : (d : E) * x = (a : E)),
      (INPUT t : 𝓞 E ⧸ Ideal.span {(d : 𝓞 E)},
        getE (t ∈ Ideal.map (Ideal.Quotient.mk (Ideal.span {(d : 𝓞 E)})) v.asIdeal)) ⟶ₑ
      getE (v.abv x ≤ 1)) := by
  eff_intro E _ h d hd a v hv x hx hm
  have he : ((d : 𝓞 E) : E) = (d : E) := map_natCast (algebraMap (𝓞 E) E) d
  rw [local_residue_test v x a (d : 𝓞 E) hv
    (by rw [he]; exact Nat.cast_ne_zero.mpr hd.ne') (by rw [he]; exact hx)]
  eff_apply can_int_local_test E d hd a
    (Ideal.map (Ideal.Quotient.mk (Ideal.span {(d : 𝓞 E)})) v.asIdeal) <;> eff

/-- Multiplication by p forces the modulus into w, including when x was
already an algebraic integer. Only multiples of p need a residue oracle. -/
theorem can_integralAt_multiple :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E],
      nfData E ⟶ₑ INPUT p : ℕ, ALL (_ : 0 < p) (w : Ideal (𝓞 E))
        (_ : (p : 𝓞 E) ∈ w),
      (INPUT d : ℕ, ALL (_ : 0 < d),
        INPUT t : 𝓞 E ⧸ Ideal.span {((d * p : ℕ) : 𝓞 E)},
        getE (t ∈ Ideal.map (Ideal.Quotient.mk (Ideal.span {((d * p : ℕ) : 𝓞 E)})) w)) ⟶ₑ
      INPUT x : E, getE (integralAt w x)) := by
  eff_intro E _ h p hp w hw hm x
  eff_obtain d hd : FIND d : ℕ, 0 < d ∧ ∀ y ∈ [x], IsIntegral ℤ ((d : E) * y)
  · eff_apply can_int_clear_list E [x] <;> eff
  have ha : IsIntegral ℤ (((d * p : ℕ) : E) * x) := by
    rw [Nat.cast_mul, mul_comm (d : E), mul_assoc]
    exact (isIntegral_natCast p).mul (hd.2 x (by simp))
  have hw' : ((d * p : ℕ) : 𝓞 E) ∈ w := by
    rw [Nat.cast_mul]
    exact w.mul_mem_left _ hw
  eff_have hmem : (INPUT t : 𝓞 E ⧸ Ideal.span {((d * p : ℕ) : 𝓞 E)},
      getE (t ∈ Ideal.map (Ideal.Quotient.mk (Ideal.span {((d * p : ℕ) : 𝓞 E)})) w))
  · eff_intro t
    eff_apply hm d hd.1 t <;> eff
  let a : 𝓞 E := ⟨((d * p : ℕ) : E) * x, ha⟩
  eff_have haz : getE a
  · eff_change getE (((d * p : ℕ) : E) * x)
    eff
  eff_apply can_integralAt_cleared E (d * p) (Nat.mul_pos hd.1 hp)
    a w hw' x rfl
  all_goals first | eff | (eff_change getE (((d * p : ℕ) : E) * x); eff)

#print axioms can_integralAt_multiple
#print axioms integralAt_residue_iff
#print axioms can_integralAt_cleared
#print axioms can_abv_cleared

end Q478.External



