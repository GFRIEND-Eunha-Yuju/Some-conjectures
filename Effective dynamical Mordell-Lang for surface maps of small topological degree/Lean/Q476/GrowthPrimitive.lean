import Mathlib

/-! Separating all the complex embeddings with a single element. -/

namespace Q476.Growth

open Polynomial

private theorem primitive_iff_separator {K : Type*} [Field K] [NumberField K] (θ : K) :
    IntermediateField.adjoin ℚ {θ} = ⊤ ↔
      Function.Injective (fun e : K →+* ℂ => e θ) := by
  rw [Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ
    (fun _ : K => IsAlgClosed.splits _) θ]
  constructor
  · intro separate e f equal
    let lift (g : K →+* ℂ) : K →ₐ[ℚ] ℂ :=
      { g with
        commutes' := fun q => DFunLike.congr_fun
          (Subsingleton.elim (g.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ)) q }
    have same : lift e = lift f := @separate (lift e) (lift f) equal
    exact congrArg (fun g : K →ₐ[ℚ] ℂ => g.toRingHom) same
  · intro separate e f equal
    have same : e.toRingHom = f.toRingHom :=
      @separate e.toRingHom f.toRingHom equal
    exact AlgHom.ext fun x => DFunLike.congr_fun same x

theorem exists_separator (K : Type*) [Field K] [NumberField K] :
    ∃ θ : K, Function.Injective (fun e : K →+* ℂ => e θ) := by
  obtain ⟨θ, primitive⟩ := Field.exists_primitive_element ℚ K
  exact ⟨θ, (primitive_iff_separator θ).mp primitive⟩

theorem separator_polynomial {K : Type*} [Field K] [NumberField K] {θ : K}
    (h : Function.Injective (fun e : K →+* ℂ => e θ)) (x : K) :
    ∃ p : Polynomial ℚ, aeval θ p = x := by
  have primitive := (primitive_iff_separator θ).mpr h
  have member : x ∈ Algebra.adjoin ℚ ({θ} : Set K) := by
    rw [← IntermediateField.adjoin_toSubalgebra, primitive,
      IntermediateField.top_toSubalgebra]
    exact Set.mem_univ x
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at member
  exact member

end Q476.Growth
