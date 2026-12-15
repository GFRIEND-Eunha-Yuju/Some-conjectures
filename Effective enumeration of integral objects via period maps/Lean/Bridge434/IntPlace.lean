import IntFix
import IntClear
import IntLocal

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField

namespace Q478.External

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1000

theorem can_image_from_membership :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E],
      INPUT d : ℕ, ALL (w : Ideal (𝓞 E)) (_ : (d : 𝓞 E) ∈ w),
      getE (fun z => z ∈ w) ⟶ₑ getE (fun y => y ∈ intImage E d w)) := by
  eff_intro E _ d w hd hw y
  eff_destruct! y with [z]
  eff_change getE (Ideal.Quotient.mk (Ideal.span {(d : 𝓞 E)}) z ∈ intImage E d w)
  rw [← int_mem_image_iff E d w hd z]
  eff

theorem can_inertia_at_place :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E], nfData E ⟶ₑ
      INPUT p : ℕ, ALL (_ : 0 < p) (v : FinPlace E) (_ : (p : 𝓞 E) ∈ v.asIdeal),
      getE (fun z => z ∈ v.asIdeal) ⟶ₑ
      ALL σ : E →ₐ[ℚ] E, getE (⇑σ) ⟶ₑ
      getE (∀ z : 𝓞 E, intRingAut σ z - z ∈ v.asIdeal)) := by
  eff_intro E _ h p hp v hv hw σ hs
  eff_have hm : getE (fun y => y ∈ intImage E p v.asIdeal)
  · eff_apply can_image_from_membership E p v.asIdeal hv <;> eff
  eff_have ht : getE (intRingAut σ)
  · eff_change getE (⇑(intRingAut σ))
    eff_apply can_intRingAut E σ <;> eff
  eff_apply can_int_fix E p hp v.asIdeal hv (intRingAut σ) <;> eff

theorem can_integral_at_place :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E], nfData E ⟶ₑ
      INPUT p : ℕ, ALL (_ : 0 < p) (v : FinPlace E) (_ : (p : 𝓞 E) ∈ v.asIdeal),
      getE (fun z => z ∈ v.asIdeal) ⟶ₑ INPUT x : E, getE (v.abv x ≤ 1)) := by
  eff_intro E _ h p hp v hv hw x
  eff_obtain d hd := can_int_clear_list E [x]
  · eff
  have hpd := Nat.mul_pos hp hd.1
  have hmem : ((p*d : ℕ) : 𝓞 E) ∈ v.asIdeal := by
    rw [Nat.cast_mul, mul_comm]
    exact v.asIdeal.mul_mem_left _ hv
  have hi : IsIntegral ℤ (((p*d : ℕ) : E) * x) := by
    rw [Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast p).mul (hd.2 x (List.mem_singleton_self x))
  eff_have hm : getE (fun y => y ∈ intImage E (p*d) v.asIdeal)
  · eff_apply can_image_from_membership E (p*d) v.asIdeal hmem <;> eff
  eff_apply can_int_local E (p*d) hpd v hmem x hi <;> eff

#print axioms can_inertia_at_place
#print axioms can_integral_at_place

end Q478.External
