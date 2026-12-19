import Mathlib

namespace Bridge434.Jac

open MvPolynomial

variable {k : Type*} [Field k] [Algebra ℚ k]

noncomputable def specAt (α : k) (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℚ →ₐ[ℚ] MvPolynomial (Fin n) k :=
  aeval (Fin.cases (motive := fun _ => MvPolynomial (Fin n) k) (C α) X)

@[simp] theorem specAt_zero_var (α : k) (n : ℕ) :
    specAt α n (X 0) = C α := by
  simp [specAt]

@[simp] theorem specAt_succ_var (α : k) (n : ℕ) (i : Fin n) :
    specAt α n (X i.succ) = X i := by
  simp [specAt]

theorem specAt_surjective (α : k) (n : ℕ)
    (h : ∀ x : k, ∃ p : Polynomial ℚ, Polynomial.aeval α p = x) :
    Function.Surjective (specAt α n) := by
  let u : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin (n + 1)) ℚ := Polynomial.aeval (X 0)
  let c := IsScalarTower.toAlgHom ℚ k (MvPolynomial (Fin n) k)
  have hu : (specAt α n).comp u = c.comp (Polynomial.aeval α) := by
    apply Polynomial.algHom_ext
    change specAt α n (Polynomial.aeval (X 0 : MvPolynomial (Fin (n + 1)) ℚ)
      (Polynomial.X : Polynomial ℚ)) = C (Polynomial.aeval α (Polynomial.X : Polynomial ℚ))
    rw [Polynomial.aeval_X, Polynomial.aeval_X, specAt_zero_var]
  intro q
  induction q using MvPolynomial.induction_on with
  | C x =>
    obtain ⟨p, rfl⟩ := h x
    exact ⟨u p, DFunLike.congr_fun hu p⟩
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨a, rfl⟩ := hp
    exact ⟨a * X i.succ, by rw [map_mul, specAt_succ_var]⟩

end Bridge434.Jac
