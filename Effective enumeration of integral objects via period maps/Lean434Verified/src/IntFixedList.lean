import IntFilterAut
import IntAutEnum
import IntBaseGenerators

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open IntermediateField

namespace Q478.External

set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 300000

variable {K E : Type} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    [IsGalois K E]

theorem int_fixed_list_exists (H : Subgroup Gal(E/K)) (n : ℕ) (σ : Fin n → Gal(E/K)) :
    ∃ l : List E, ∀ i, l.map (σ i) = l ↔ σ i ∈ H := by
  have hw (i : Fin n) : ∃ x : E, x ∈ fixedField H ∧ (σ i ∉ H → σ i x ≠ x) := by
    by_cases h : σ i ∈ H
    · exact ⟨0, zero_mem _, fun hn => (hn h).elim⟩
    have hn : σ i ∉ (fixedField H).fixingSubgroup := by
      rwa [fixingSubgroup_fixedField]
    rw [IntermediateField.mem_fixingSubgroup_iff] at hn
    push Not at hn
    obtain ⟨x,hx,he⟩ := hn
    exact ⟨x,hx,fun _ => he⟩
  choose x hx he using hw
  refine ⟨List.ofFn x, fun i => ?_⟩
  rw [show (List.ofFn x).map (σ i) = List.ofFn x ↔
      ∀ a ∈ List.ofFn x, σ i a = a by
    simpa using List.map_eq_map_iff (g := id) (f := σ i) (l := List.ofFn x)]
  constructor
  · intro h
    by_contra hn
    exact he i hn (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · intro h a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    have hm : σ i ∈ (fixedField H).fixingSubgroup := by rwa [fixingSubgroup_fixedField]
    rw [IntermediateField.mem_fixingSubgroup_iff] at hm
    exact hm _ (hx j)

theorem int_fixed_list_correct (H : Subgroup Gal(E/K)) (n : ℕ) (σ : Fin n → Gal(E/K))
    (hs : Function.Surjective σ) (l : List E) (hl : ∀ i, l.map (σ i) = l ↔ σ i ∈ H) :
    IntermediateField.adjoin K {x | x ∈ l} = fixedField H := by
  have he : (IntermediateField.adjoin K {x | x ∈ l}).fixingSubgroup = H := by
    ext g
    obtain ⟨i,rfl⟩ := hs g
    exact (int_fix_generators _ l rfl (σ i)).trans (hl i)
  rw [← he, IsGalois.fixedField_fixingSubgroup]

theorem can_int_fixed_list :
    Can (ALL (K : Type) [Field K] [NumberField K] (E : IntermediateField ℚ ℂ)
      [NumberField E] [Algebra K E] [IsGalois K E], nfData E ⟶ₑ
      ALL (H : Subgroup Gal(E/K)), INPUT n : ℕ,
      ALL (σ : Fin n → Gal(E/K)) (_ : Function.Surjective σ),
      getE (fun i => ⇑(σ i)) ⟶ₑ getE (fun i => σ i ∈ H) ⟶ₑ
      FIND l : List E, IntermediateField.adjoin K {x | x ∈ l} = fixedField H) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  eff_intro K _ _ E _ _ _ hE H n σ hs ha hm
  eff_obtain l hl : FIND l : List E, ∀ i : Fin n,
      l.map ((fun j => ⇑(σ j)) i) = l ↔ (fun j => σ j ∈ H) i
  · eff_search
    · exact int_fixed_list_exists H n σ
    · eff
    · eff
  eff_use l
  · eff
  exact int_fixed_list_correct H n σ hs l hl

#print axioms can_int_fixed_list
end Q478.External

