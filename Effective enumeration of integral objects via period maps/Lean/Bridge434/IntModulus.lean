import IntClear
import IntUnder

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open NumberField

namespace Q478.External

set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 1400

theorem can_int_modulus :
    Can (ALL (K : Type) [Field K] [NumberField K]
      (E : IntermediateField ℚ ℂ) [NumberField E] [Algebra K E]
      (p : Ideal (𝓞 K)) [p.IsMaximal] (_ : p ≠ ⊥)
      (l : List (𝓞 K)) (_ : Ideal.span {z | z ∈ l} = p),
      getE (l.map (algebraMap (𝓞 K) (𝓞 E))) ⟶ₑ
      FIND d : ℕ, 0 < d ∧ (d : 𝓞 K) ∈ p) := by
  eff_intro K _ _ E _ _ p _ hp l hl hm
  let xs := l.map (algebraMap (𝓞 K) (𝓞 E))
  eff_obtain d hd := can_int_clear_list E (xs.map (fun y : 𝓞 E => (y : E)⁻¹))
  · unfold xs
    eff
  eff_use d
  · eff
  refine ⟨hd.1, ?_⟩
  have hn : ∃ x ∈ l, x ≠ 0 := by
    by_contra! h
    apply hp
    rw [← hl]
    exact bot_unique (Ideal.span_le.mpr (fun x hx => Ideal.mem_bot.mpr (h x hx)))
  obtain ⟨x, hx, hnx⟩ := hn
  obtain ⟨⟨w, hw, hwp⟩⟩ := (inferInstance : Nonempty (p.primesOver (𝓞 E)))
  let y := algebraMap (𝓞 K) (𝓞 E) x
  have hy : y ∈ xs := List.mem_map.mpr ⟨x, hx, rfl⟩
  have hym : y ∈ w := by
    have h : x ∈ p := hl ▸ Ideal.subset_span hx
    rw [w.over_def p] at h
    exact h
  have hny : (y : E) ≠ 0 := by
    intro h
    have he : algebraMap K E (x : K) = 0 := h
    exact hnx (RingOfIntegers.ext ((map_eq_zero_iff _ (algebraMap K E).injective).mp he))
  let z : 𝓞 E := ⟨(d : E) * (y : E)⁻¹,
    hd.2 ((y : E)⁻¹) (List.mem_map_of_mem (f := fun u : 𝓞 E => (u : E)⁻¹) hy)⟩
  have he : z * y = (d : 𝓞 E) := by
    apply RingOfIntegers.ext
    change (d : E) * (y : E)⁻¹ * (y : E) = algebraMap (𝓞 E) E (d : 𝓞 E)
    rw [mul_assoc, inv_mul_cancel₀ hny, mul_one, map_natCast]
  rw [w.over_def p]
  change algebraMap (𝓞 K) (𝓞 E) (d : 𝓞 K) ∈ w
  rw [map_natCast, ← he]
  exact w.mul_mem_left z hym

#print axioms can_int_modulus

end Q478.External


