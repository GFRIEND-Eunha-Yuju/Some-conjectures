import Q476.AlgoPlaces
import Batteries.Tactic.OpenPrivate

/-! The archimedean factor of the relative height under a finite extension. -/

namespace Q476.Algo.Absolute

open NumberField
open private prod_over_embeddings from Q476.AlgoPlaces

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

/-- The extensions of a given embedding are exactly the algebra maps for
the corresponding scalar action on the complex numbers. -/
private theorem card_extensions (ψ : K →+* ℂ) :
    Nat.card {σ : E →+* ℂ // σ.comp (algebraMap K E) = ψ} = Module.finrank K E := by
  letI : Algebra K ℂ := ψ.toAlgebra
  let extensions : {σ : E →+* ℂ // σ.comp (algebraMap K E) = ψ} ≃ (E →ₐ[K] ℂ) :=
    { toFun := fun σ => ⟨σ.val, fun k => DFunLike.congr_fun σ.property k⟩
      invFun := fun σ => ⟨σ.toRingHom, σ.comp_algebraMap⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr extensions, Nat.card_eq_fintype_card, AlgHom.card]

private theorem prod_restrict (value : (K →+* ℂ) → ℝ) :
    (∏ σ : E →+* ℂ, value (σ.comp (algebraMap K E))) =
      (∏ ψ : K →+* ℂ, value ψ) ^ Module.finrank K E := by
  classical
  rw [← Fintype.prod_fiberwise' (fun σ : E →+* ℂ => σ.comp (algebraMap K E)) value,
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl ?_
  intro ψ _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card, card_extensions]

theorem embedding_prod_map (x : Fin 2 → K) :
    (∏ σ : E →+* ℂ, ⨆ i, ‖σ (algebraMap K E (x i))‖) =
      (∏ ψ : K →+* ℂ, ⨆ i, ‖ψ (x i)‖) ^ Module.finrank K E :=
  prod_restrict (E := E) (fun ψ : K →+* ℂ => ⨆ i, ‖ψ (x i)‖)

theorem embedding_prod_eq_places (x : Fin 2 → K) :
    (∏ ψ : K →+* ℂ, ⨆ i, ‖ψ (x i)‖) =
      ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult :=
  prod_over_embeddings (fun v : InfinitePlace K => ⨆ i, v (x i))

theorem infinite_prod_map (x : Fin 2 → K) :
    (∏ v : InfinitePlace E, (⨆ i, v (algebraMap K E (x i))) ^ v.mult) =
      (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ^ Module.finrank K E := by
  rw [← embedding_prod_eq_places (fun i => algebraMap K E (x i)),
    ← embedding_prod_eq_places x, embedding_prod_map]

end Q476.Algo.Absolute
