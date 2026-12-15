import IntLocalTest
import IntImage
import LocalResidue

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField

namespace Q478.External

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1000

theorem can_int_local :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E], nfData E ⟶ₑ
      INPUT d : ℕ, ALL (_ : 0 < d) (v : FinPlace E) (_ : (d : 𝓞 E) ∈ v.asIdeal),
      getE (fun y => y ∈ intImage E d v.asIdeal) ⟶ₑ
      INPUT x : E, ALL (_ : IsIntegral ℤ ((d : E) * x)), getE (v.abv x ≤ 1)) := by
  eff_intro E _ h d hd v hv hw x hx
  let a : 𝓞 E := ⟨(d : E) * x, hx⟩
  have hn : ((d : 𝓞 E) : E) ≠ 0 := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_natCast]
    exact Nat.cast_ne_zero.mpr hd.ne'
  have ha : ((d : 𝓞 E) : E) * x = a := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_natCast]
    rfl
  rw [local_residue_test v x a (d : 𝓞 E) hv hn ha]
  eff_have he : getE a
  · eff_change getE ((d : E) * x)
    eff
  eff_apply can_int_local_test E d hd a (intImage E d v.asIdeal) <;> eff

#print axioms can_int_local

end Q478.External
