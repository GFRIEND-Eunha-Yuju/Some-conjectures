import Mathlib
import Q475.Conjugate

namespace Q475

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- A semilinear automorphism preserving the generators preserves algebraicity
over the intermediate field they generate. -/
theorem isAlgebraic_conjugate_adjoin (S : Set F)
    (σ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ) (τ : F ≃+* F)
    (hσ : ∀ z : ℂ, τ (algebraMap ℂ F z) = algebraMap ℂ F (σ z))
    (hS : ∀ x ∈ S, τ x = x)
    {x : F} (hx : IsAlgebraic (IntermediateField.adjoin ℂ S) x) :
    IsAlgebraic (IntermediateField.adjoin ℂ S) (τ x) := by
  let K := IntermediateField.adjoin ℂ S
  have hK : ∀ z ∈ K, τ z ∈ K := by
    intro z hz
    refine IntermediateField.adjoin_induction ℂ
      (motive := fun w _ => τ w ∈ K) ?_ ?_ ?_ ?_ ?_ hz
    · intro w hw
      rw [hS w hw]
      exact IntermediateField.subset_adjoin ℂ S hw
    · intro w
      rw [hσ w]
      exact K.algebraMap_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact K.add_mem ha hb
    · intro a _ ha
      rw [map_inv₀]
      exact K.inv_mem ha
    · intro a b _ _ ha hb
      rw [map_mul]
      exact K.mul_mem ha hb
  let f : K →+* K :=
    { toFun := fun z => ⟨τ z, hK z z.property⟩
      map_zero' := Subtype.ext (map_zero τ)
      map_one' := Subtype.ext (map_one τ)
      map_add' := fun a b => Subtype.ext (map_add τ (a : F) (b : F))
      map_mul' := fun a b => Subtype.ext (map_mul τ (a : F) (b : F)) }
  exact hx.ringHom_of_comp_eq f τ.toRingHom f.injective (RingHom.ext fun _ => rfl)

set_option maxHeartbeats 800000 in
/-- If the logarithms are independent over the algebraic numbers and the
coefficient tuple is fixed by lifts of the complex automorphisms, then
algebraicity of their linear combination separates into every coefficient. -/
theorem isAlgebraic_of_conjugate_sum {r : ℕ} (S : Set F)
    (β : Fin r → ℂ) (γ : Fin r → F)
    (hβ : LinearIndependent (algebraicClosure ℚ ℂ) β)
    (hext : ∀ σ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ, ∃ τ : F ≃+* F,
      (∀ z : ℂ, τ (algebraMap ℂ F z) = algebraMap ℂ F (σ z)) ∧
      (∀ j, τ (γ j) = γ j) ∧ (∀ x ∈ S, τ x = x))
    (halg : IsAlgebraic (IntermediateField.adjoin ℂ S)
      (∑ j, algebraMap ℂ F (β j) * γ j)) (j : Fin r) :
    IsAlgebraic (IntermediateField.adjoin ℂ S) (γ j) := by
  classical
  let K := IntermediateField.adjoin ℂ S
  have lin : ∀ v ∈ Submodule.span ℂ (Set.range
      (fun σ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ => fun l => σ (β l))),
      IsAlgebraic K (∑ l, algebraMap ℂ F (v l) * γ l) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨σ, rfl⟩ := hw
      obtain ⟨τ, hσ, hγ, hS⟩ := hext σ
      have h := isAlgebraic_conjugate_adjoin S σ τ hσ hS halg
      simpa only [map_sum, map_mul, hσ, hγ] using h
    | zero => simpa only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]
        using (isAlgebraic_zero : IsAlgebraic K (0 : F))
    | add v w _ _ hv hw =>
      simpa only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] using hv.add hw
    | smul a v _ hv =>
      have ha : IsAlgebraic K (algebraMap ℂ F a) := by
        exact isAlgebraic_algebraMap (A := F) (⟨algebraMap ℂ F a, K.algebraMap_mem a⟩ : K)
      simpa only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum] using ha.mul hv
  have h := lin _ (single_mem_span_conjugates β hβ j)
  simpa [Pi.single_apply, apply_ite] using h

end Q475
