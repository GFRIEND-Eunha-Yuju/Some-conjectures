import IntExtensionInput


open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open IntermediateField

namespace Q478.External

set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 1400

theorem int_fix_generators {K E : Type} [Field K] [Field E] [Algebra K E]
    (L : IntermediateField K E) (l : List E)
    (hl : IntermediateField.adjoin K {z | z ∈ l} = L) (σ : Gal(E/K)) :
    σ ∈ L.fixingSubgroup ↔ l.map σ = l := by
  rw [← hl, IntermediateField.mem_fixingSubgroup_iff,
    show l.map σ = l ↔ ∀ a ∈ l, σ a = a by
      simpa using List.map_eq_map_iff (g := id) (f := σ) (l := l)]
  refine ⟨fun h a ha => h a (subset_adjoin K _ ha), fun h a ha => ?_⟩
  induction ha using adjoin_induction with
  | mem => exact h _ ‹_›
  | algebraMap => exact σ.commutes _
  | add _ _ _ _ ih ih' => rw [map_add, ih, ih']
  | mul _ _ _ _ ih ih' => rw [map_mul, ih, ih']
  | inv _ _ ih => rw [map_inv₀, ih]

theorem can_int_filter_aut :
    Can (ALL (K : Type) [Field K] (E : IntermediateField ℚ ℂ) [Algebra K E]
      (L : IntermediateField K E), INPUT l : List E,
      ALL (_ : IntermediateField.adjoin K {z | z ∈ l} = L),
      INPUT n : ℕ, ALL (σ : Fin n → Gal(E/K)) (_ : Function.Surjective σ),
      getE (fun i => ⇑(σ i)) ⟶ₑ
      SOME (m : ℕ) (τ : Fin m → Gal(E/K)),
        ensureE (∀ g : Gal(E/K), g ∉ L.fixingSubgroup ↔ ∃ i, τ i = g)
          (getE m ∧ₑ getE (fun i => ⇑(τ i)))) := by
  eff_intro K _ E _ L l hl n σ hs hf
  let P := fun i => l.map (σ i) ≠ l
  eff_have hp : getE P
  · eff_intro i
    eff_change getE (l.map ((fun j => ⇑(σ j)) i) ≠ l)
    eff
  eff_obtain m e := can_equiv_fin (Subtype P)
  · eff
  eff_use m
  eff_use fun i => σ (e i).val
  eff_split
  · eff_split
    · eff
    · eff_change getE (fun i => (fun j => ⇑(σ j)) (e i).val)
      eff
  intro g
  rw [int_fix_generators L l hl g]
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := hs g
    obtain ⟨j, hj⟩ := e.surjective ⟨i, h⟩
    exact ⟨j, congrArg (fun z : Subtype P => σ z.val) hj⟩
  · rintro ⟨i, rfl⟩
    exact (e i).property

#print axioms can_int_filter_aut

end Q478.External


