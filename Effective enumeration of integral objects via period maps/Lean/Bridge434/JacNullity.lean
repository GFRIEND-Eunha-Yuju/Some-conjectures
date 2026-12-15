import JacRank

namespace Bridge434.Jac

variable {F ι σ T : Type*} [Field F] [Fintype ι] [Fintype σ]
    [AddCommGroup T] [Module F T] [FiniteDimensional F T]

theorem rank_add_tangent_finrank (A : Matrix ι σ F) (f : T →ₗ[F] (σ → F))
    (hf : Function.Injective f) (hker : ∀ w, A.mulVec w = 0 ↔ ∃ v, f v = w) :
    A.rank + Module.finrank F T = Fintype.card σ := by
  have hk : LinearMap.ker A.mulVecLin = LinearMap.range f := by
    ext w
    exact hker w
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [hk, LinearMap.finrank_range_of_inj hf, Module.finrank_fintype_fun_eq_card] at h
  exact h

theorem exists_minor_of_nullity (A : Matrix ι σ F) {n : ℕ}
    (hr : A.rank + Module.finrank F T = Fintype.card σ)
    (hn : Module.finrank F T = n) :
    ∃ a : Fin (Fintype.card σ - n) → ι, ∃ b : Fin (Fintype.card σ - n) → σ,
      (A.submatrix a b).det ≠ 0 := by
  apply (le_rank_iff_exists_minor A _).mp
  omega

end Bridge434.Jac
