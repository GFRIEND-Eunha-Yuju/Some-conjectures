import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
Selection of a transcendental coordinate for §3. Descend through the
finite list of generators, retaining finiteness over the current field.
An algebraic last step can be removed using transitivity of finiteness.
-/

namespace Q474.Geometry

open IntermediateField

variable {G F κ : Type*} [Field G] [Field F] [Algebra G F]

/-- A finite extension of a finitely generated field of positive
transcendence degree admits a one-variable presentation using one of
the specified generators as the variable. -/
theorem exists_transcendental_of_finite_adjoin (s : Finset F)
    (finite : Module.Finite (adjoin G (s : Set F)) F)
    (nonalg : ¬ Algebra.IsAlgebraic G F) :
    ∃ z ∈ s, ∃ L : IntermediateField G F,
      Transcendental L z ∧ Module.Finite (adjoin L ({z} : Set F)) F := by
  classical
  refine IntermediateField.induction_on_adjoin_finset (F := G) s
    (fun K => Module.Finite K F → ∃ z ∈ s, ∃ L : IntermediateField G F,
      Transcendental L z ∧ Module.Finite (adjoin L ({z} : Set F)) F) ?_ ?_ finite
  · intro h
    haveI : Module.Finite G F := Module.Finite.trans (⊥ : IntermediateField G F) F
    exact (nonalg (Algebra.IsAlgebraic.of_finite G F)).elim
  · intro K z hz ih h
    haveI : Module.Finite (adjoin K ({z} : Set F)) F := h
    by_cases alg : IsAlgebraic K z
    · haveI : Module.Finite K (adjoin K ({z} : Set F)) :=
        IntermediateField.adjoin.finiteDimensional alg.isIntegral
      exact ih (Module.Finite.trans (adjoin K ({z} : Set F)) F)
    · exact ⟨z, hz, K, alg, inferInstance⟩

/-- Choose a coordinate of a generating family so that the full function
field is finite over a simple transcendental extension of an intermediate field. -/
theorem exists_transcendental_coordinate [Finite κ] (x : κ → F)
    (hgen : adjoin G (Set.range x) = ⊤)
    (nonalg : ¬ Algebra.IsAlgebraic G F) :
    ∃ i : κ, ∃ L : IntermediateField G F,
      Transcendental L (x i) ∧ Module.Finite (adjoin L ({x i} : Set F)) F := by
  classical
  have finite : Module.Finite (adjoin G ((Set.finite_range x).toFinset : Set F)) F := by
    rw [Set.Finite.coe_toFinset, hgen]
    exact Module.Finite.of_surjective (Algebra.linearMap (⊤ : IntermediateField G F) F)
      (fun y => ⟨⟨y, IntermediateField.mem_top⟩, rfl⟩)
  obtain ⟨z, hz, L, ht, hf⟩ :=
    exists_transcendental_of_finite_adjoin (Set.finite_range x).toFinset finite nonalg
  obtain ⟨i, rfl⟩ := (Set.Finite.mem_toFinset (Set.finite_range x)).mp hz
  exact ⟨i, L, ht, hf⟩

end Q474.Geometry
