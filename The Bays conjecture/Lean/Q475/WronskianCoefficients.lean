import Mathlib

namespace Q475

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {ι τ : Type*}

/-- Even if the coefficients lie in the extension field, evaluation on a
fixed finite-dimensional space takes values in a finite-dimensional space. -/
theorem fg_polynomial_values (V : Submodule K F) (hV : V.FG) (P : MvPolynomial ι F) :
    ∃ U : Submodule K F, U.FG ∧ ∀ x : ι → F, (∀ i, x i ∈ V) →
      MvPolynomial.eval x P ∈ U := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Submodule.span K {a}, Submodule.fg_span_singleton a, fun x _ => ?_⟩
    rw [MvPolynomial.eval_C]
    exact Submodule.subset_span (Set.mem_singleton a)
  | add P Q hP hQ =>
    obtain ⟨U, hU, hPU⟩ := hP
    obtain ⟨W, hW, hQW⟩ := hQ
    refine ⟨U ⊔ W, hU.sup hW, fun x hx => ?_⟩
    rw [MvPolynomial.eval_add]
    exact Submodule.add_mem_sup (hPU x hx) (hQW x hx)
  | mul_X P i hP =>
    obtain ⟨U, hU, hPU⟩ := hP
    refine ⟨U * V, hU.mul hV, fun x hx => ?_⟩
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact Submodule.mul_mem_mul (hPU x hx) (hx i)

/-- One space suffices for every member of a finite family of polynomials. -/
theorem fg_polynomial_family_values [Fintype τ]
    (V : Submodule K F) (hV : V.FG) (P : τ → MvPolynomial ι F) :
    ∃ U : Submodule K F, U.FG ∧ ∀ x : ι → F, (∀ i, x i ∈ V) →
      ∀ t : τ, MvPolynomial.eval x (P t) ∈ U := by
  choose U hU hmem using fun t => fg_polynomial_values V hV (P t)
  exact ⟨⨆ t, U t, Submodule.fg_iSup U hU,
    fun x hx t => Submodule.mem_iSup_of_mem t (hmem t x hx)⟩

end Q475
