import VolumeDet

open MvPolynomial Bridge434.Jac

namespace Q478.External

variable {σ τ k : Type} [Field k] [DecidableEq σ] [DecidableEq τ]

theorem derivative_rename_equiv (ρ : σ ≃ τ) (p : MvPolynomial τ k) (i : σ) :
    rename ρ (pderiv i (rename ρ.symm p)) = pderiv (ρ i) p := by
  rw [← pderiv_rename ρ.injective, rename_rename, ρ.self_comp_symm, rename_id_apply]

theorem twist_rename_equiv (ρ : σ ≃ τ) (a b j : σ) :
    rename ρ (twistRow (X : σ → MvPolynomial σ k) a b j) =
      twistRow (X : τ → MvPolynomial τ k) (ρ a) (ρ b) (ρ j) := by
  simp only [twistRow, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, map_sub, map_mul, rename_X, ρ.injective.eq_iff]
  split_ifs <;> simp

#print axioms derivative_rename_equiv
#print axioms twist_rename_equiv

end Q478.External
