import IntPlace

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField

namespace Q478.External

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1400

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E]

theorem int_under_iff (p : Ideal (𝓞 K)) [hp : p.IsMaximal]
    (l : List (𝓞 K)) (hl : Ideal.span {z | z ∈ l} = p) (v : FinPlace E) :
    v.asIdeal.under (𝓞 K) = p ↔
      ∀ y ∈ l.map (algebraMap (𝓞 K) (𝓞 E)), y ∈ v.asIdeal := by
  have he : p ≤ v.asIdeal.under (𝓞 K) ↔
      ∀ y ∈ l.map (algebraMap (𝓞 K) (𝓞 E)), y ∈ v.asIdeal := by
    rw [← hl, Ideal.span_le]
    constructor
    · intro h y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact h hx
    · intro h x hx
      exact h _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  rw [← he]
  constructor
  · exact fun h => le_of_eq h.symm
  · intro h
    have hi : (v.asIdeal.under (𝓞 K)).IsPrime := inferInstance
    exact (hp.eq_of_le hi.ne_top h).symm

#print axioms int_under_iff

end Q478.External
