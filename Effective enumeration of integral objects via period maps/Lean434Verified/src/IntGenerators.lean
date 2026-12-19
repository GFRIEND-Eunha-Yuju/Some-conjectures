import IntPlaceSearch

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField

namespace Q478.External

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1600

theorem can_int_generators :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT d : ℕ, ALL (_ : 0 < d) (w : Ideal (𝓞 K)) (_ : (d : 𝓞 K) ∈ w),
      getE (fun x => x ∈ w) ⟶ₑ
      FIND l : List (𝓞 K), Ideal.span {z | z ∈ l} = w) := by
  classical
  eff_intro K _ h d hd w hw hm
  eff_have hf : finData (𝓞 K ⧸ Ideal.span {(d : 𝓞 K)})
  · eff_apply can_intRing_quot_finData K d hd <;> eff
  eff_have ht : getE (fun y => y ∈ intImage K d w)
  · eff_apply can_image_from_membership K d w hw <;> eff
  let f := Ideal.Quotient.mk (Ideal.span {(d : 𝓞 K)})
  eff_obtain l hl : FIND l : List (𝓞 K), ∀ y, y ∈ intImage K d w ↔ y ∈ l.map f
  · eff_search
    · letI := badPrime_finite K d hd
      letI := Fintype.ofFinite (𝓞 K ⧸ Ideal.span {(d : 𝓞 K)})
      choose g hg using (show Function.Surjective f from Ideal.Quotient.mk_surjective)
      let ys := (Finset.univ.filter fun y => y ∈ intImage K d w).toList
      refine ⟨ys.map g, fun y => ?_⟩
      rw [List.map_map, show (⇑f ∘ g) = id from funext hg, List.map_id]
      simp [ys]
    · eff
    · unfold f
      eff
  eff_use ((d : 𝓞 K) :: l)
  · eff
  have hx (z : 𝓞 K) : z ∈ w ↔ f z ∈ l.map f :=
    (int_mem_image_iff K d w hw z).trans (hl _)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzl
    · exact hw
    · exact (hx z).mpr (List.mem_map_of_mem hzl)
  · intro z hz
    obtain ⟨a, ha, he⟩ := List.mem_map.mp ((hx z).mp hz)
    have hle : Ideal.span {(d : 𝓞 K)} ≤ Ideal.span {x | x ∈ (d : 𝓞 K) :: l} :=
      Ideal.span_mono (Set.singleton_subset_iff.mpr (List.mem_cons_self ..))
    have hs := hle (Ideal.Quotient.eq.mp he)
    have ht' := (Ideal.span {x | x ∈ (d : 𝓞 K) :: l}).sub_mem
      (show a ∈ Ideal.span {x | x ∈ (d : 𝓞 K) :: l} from
        Ideal.subset_span (List.mem_cons_of_mem _ ha)) hs
    simpa using ht'

#print axioms can_int_generators

end Q478.External
