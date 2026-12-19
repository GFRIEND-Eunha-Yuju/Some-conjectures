import ResidueTest
import OAI.NumberTheory.Transcendence.Arith.Place.Value

open NumberField OAI.NumberTheory.Transcendence.Arith

namespace Q478.External

theorem local_residue_test {E : Type} [Field E] [NumberField E]
    (v : FinPlace E) (x : E) (a d : 𝓞 E) (hd : d ∈ v.asIdeal)
    (hne : (d : E) ≠ 0) (hx : (d : E) * x = a) :
    v.abv x ≤ 1 ↔ ∃ t : 𝓞 E ⧸ Ideal.span {d},
      t ∉ Ideal.map (Ideal.Quotient.mk (Ideal.span {d})) v.asIdeal ∧
      t * Ideal.Quotient.mk (Ideal.span {d}) a = 0 := by
  rw [← residue_clear_iff v.asIdeal a d hd]
  constructor
  · intro h
    obtain ⟨n, s, hs⟩ := v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp h)
    refine ⟨s.val, s.property, n, ?_⟩
    change x * (s.val : E) = (n : E) at hs
    apply Subtype.ext
    change (s.val : E) * a = (d : E) * n
    rw [← hx, ← hs, mul_left_comm, mul_comm (s.val : E)]
  · rintro ⟨s, hs, n, hn⟩
    have he : x * (s : E) = (n : E) := by
      apply mul_left_cancel₀ hne
      rw [← mul_assoc, hx, mul_comm]
      exact congrArg (fun z : 𝓞 E => (z : E)) hn
    have h := v.abv_le_one n
    rwa [← he, map_mul, (v.abv_eq_one_iff s).mpr hs, mul_one] at h

#print axioms local_residue_test
end Q478.External

