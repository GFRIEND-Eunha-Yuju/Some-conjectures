import VolumeRename
import JacMinor

open MvPolynomial Bridge434.Jac

namespace Q478.External

theorem minor_rename_equiv {σ τ k F r : Type} [Field k] [Field F] [Algebra k F]
    [DecidableEq σ] [DecidableEq τ] [Fintype r] [DecidableEq r]
    (ρ : σ ≃ τ) (p : r → MvPolynomial τ k) (a : r → τ) (x : τ → F) :
    aeval (x ∘ ρ) (minorPoly (fun j => rename ρ.symm (p j)) id (ρ.symm ∘ a)) =
      aeval x (minorPoly p id a) := by
  rw [aeval_minorPoly, aeval_minorPoly]
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.of_apply, id_eq, Function.comp_apply]
  rw [← aeval_rename, derivative_rename_equiv, ρ.apply_symm_apply]

#print axioms minor_rename_equiv

end Q478.External
