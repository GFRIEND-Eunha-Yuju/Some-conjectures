import IntAwayRam
import IntAwayPoint
import IntAutEnum
import IntBaseGenerators

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField

namespace Q478.External

set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 350000

theorem can_int_away :
    Can (ALL (K E : IntermediateField ℚ ℂ) [NumberField K] [NumberField E]
      [Algebra K E] [IsGalois K E], nfData K ⟶ₑ nfData E ⟶ₑ
      ALL (_ : ∀ x : K, (algebraMap K E x : ℂ) = (x : ℂ))
        (L : IntermediateField K E), INPUT b : List E,
      ALL (_ : IntermediateField.adjoin K {x | x ∈ b} = L),
      INPUT xs : List E, FIND d : ℕ, 0 < d ∧
        ∀ v : FinPlace K, (d : 𝓞 K) ∉ v.asIdeal →
        ∃ w : FinPlace E, w.asIdeal.under (𝓞 K) = v.asIdeal ∧
          (∀ x ∈ xs, w.abv x ≤ 1) ∧
          (w.asIdeal.under (𝓞 L)).ramificationIdx (𝓞 K) = 1) := by
  eff_intro K E _ _ _ _ hK hE hi L b hb xs
  eff_have hι : getE (⇑(algebraMap K E))
  · eff_intro x
    eff_change exactC (algebraMap K E x)
    rw [hi]
    eff
  eff_obtain k hk := can_int_base_generators K
  · eff
  eff_obtain m g hg (ha) := can_int_aut_enum K E k hk
  · eff
  · eff
  eff_obtain n σ hσ (ht) := can_int_filter_aut K E L b hb m g hg
  · eff
  · eff
  · eff
  let ys := (List.ofFn (fun i : Fin n => i)).flatMap fun i =>
    b.map (fun x : E => (σ i x - x)⁻¹)
  eff_obtain d hd := can_int_clear_list E (xs ++ b ++ ys)
  · unfold ys
    eff
  eff_use d
  · eff
  refine ⟨hd.1, fun v hv => int_away_point L v d hv xs ?_ ?_⟩
  · intro x hx
    exact hd.2 x (by simp [hx])
  · apply int_away_ramification L b hb n σ hσ d
    · intro x hx
      exact hd.2 x (by simp [hx])
    · intro i x hx
      apply hd.2
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨i, List.mem_ofFn.mpr ⟨i, rfl⟩,
        List.mem_map.mpr ⟨x, hx, rfl⟩⟩

#print axioms can_int_away

end Q478.External
