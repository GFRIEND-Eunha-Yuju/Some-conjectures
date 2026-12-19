import LocalResidue
import InertiaLocal

open OAI.NumberTheory.Transcendence.Arith NumberField Bridge434.Inertia

namespace Q478.External

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1400

theorem int_at_abv {E : Type} [Field E] [NumberField E] (v : FinPlace E) (x : E) :
    integralAt v.asIdeal x ↔ v.abv x ≤ 1 := by
  constructor
  · rintro ⟨s, hs, n, hn⟩
    change (s : E) * x = (n : E) at hn
    have h := v.abv_le_one n
    rwa [← hn, map_mul, (v.abv_eq_one_iff s).mpr hs, one_mul] at h
  · intro h
    obtain ⟨n, s, hs⟩ := v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp h)
    refine ⟨s.val, s.property, n, ?_⟩
    rw [mul_comm]
    exact hs

#print axioms int_at_abv

end Q478.External
