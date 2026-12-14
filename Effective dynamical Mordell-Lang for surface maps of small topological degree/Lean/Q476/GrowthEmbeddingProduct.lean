import Mathlib

namespace Q476.Growth

open NumberField

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

/-- At a rational argument the determinant is the field norm. Agreement
on those arguments determines the polynomial over the complex numbers. -/
theorem embedding_charpoly (b : Module.Basis (Fin r) ℚ K) (θ : K) (z : ℂ) :
    ((Algebra.leftMulMatrix b θ).charpoly.map (algebraMap ℚ ℂ)).eval z =
      ∏ e : K →+* ℂ, (z - e θ) := by
  classical
  have identity : (Algebra.leftMulMatrix b θ).charpoly.map (algebraMap ℚ ℂ) =
      ∏ e : K →+* ℂ, (Polynomial.X - Polynomial.C (e θ)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (algebraMap ℚ ℂ).injective).mono ?_
    rintro _ ⟨q, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.eval_map_apply, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix,
      LinearMap.eval_charpoly, ← (Algebra.lmul ℚ K).commutes q, ← map_sub,
      ← Algebra.norm_apply, Algebra.norm_eq_prod_embeddings]
    symm
    refine Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) _ _ ?_
    intro e
    rw [map_sub, AlgHom.commutes]
    rfl
  rw [identity]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- A small squared residual forces a nearby image without extracting a root. -/
theorem exists_near_embedding (b : Module.Basis (Fin r) ℚ K) (θ : K) (z : ℂ)
    {ε : ℝ} (hε : 0 < ε)
    (small : ‖((Algebra.leftMulMatrix b θ).charpoly.map (algebraMap ℚ ℂ)).eval z‖ ^ 2 <
      (ε ^ r) ^ 2) :
    ∃ e : K →+* ℂ, ‖z - e θ‖ < ε := by
  by_contra! far
  rw [embedding_charpoly, norm_prod] at small
  have lower : ε ^ r ≤ ∏ e : K →+* ℂ, ‖z - e θ‖ := by
    calc
      ε ^ r = ∏ _ : K →+* ℂ, ε := by
        rw [Finset.prod_const, Finset.card_univ, NumberField.Embeddings.card,
          Module.finrank_eq_card_basis b, Fintype.card_fin]
      _ ≤ ∏ e : K →+* ℂ, ‖z - e θ‖ :=
        Finset.prod_le_prod₀ (fun _ _ => hε.le) (fun e _ => far e)
  exact (not_lt_of_ge (pow_le_pow_left₀ (pow_nonneg hε.le r) lower 2)) small

end Q476.Growth
