import Q475.DenominatorBase
import Q475.WronskianCoefficients

namespace Q475

/-- The finitely many generator coordinates serve two purposes. Their span
over the algebraic numbers controls polynomial evaluation, and their integral
span controls the multiplicative group after exponentiation. -/
theorem fg_gamma_values {n : ℕ} (Γ : AddSubgroup (Fin n → ℂ)) (hfg : Γ.FG)
    (B : Finset (ExpBlock n)) :
    ∃ V : Submodule (algebraicClosure ℚ ℂ) ℂ, V.FG ∧
      (∀ x ∈ Γ, ∀ b ∈ B, ∀ u ∈ b.support, MvPolynomial.eval x (b.coeff u) ∈ V) ∧
      ∃ (r : ℕ) (g : Fin r → ℂ), (∀ j, g j ≠ 0) ∧
        ∀ x ∈ Γ, ∀ i, ∃ m : Fin r → ℤ, Complex.exp (x i) = ∏ j, g j ^ m j := by
  classical
  obtain ⟨S, hS, hfin⟩ := (AddSubgroup.fg_iff Γ).mp hfg
  let : Fintype ↥S := hfin.fintype
  let e := Fintype.equivFin (↥S × Fin n)
  let β : Fin (Fintype.card (↥S × Fin n)) → ℂ :=
    fun j => (e.symm j).1.val (e.symm j).2
  have hspan (R : Type) [CommRing R] [Algebra R ℂ]
      (x : Fin n → ℂ) (hx : x ∈ Γ) (i : Fin n) :
      x i ∈ Submodule.span R (Set.range β) := by
    rw [← hS] at hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      refine Submodule.subset_span ⟨e (⟨x, hx⟩, i), ?_⟩
      simp only [β, Equiv.symm_apply_apply]
    | zero => simp
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | neg x _ hx => exact Submodule.neg_mem _ hx
  let W := Submodule.span (algebraicClosure ℚ ℂ) (Set.range β)
  have hW : W.FG := Submodule.fg_span (Set.finite_range β)
  let P : (Σ b : ↥B, ↥b.val.support) → MvPolynomial (Fin n) ℂ :=
    fun a => a.1.val.coeff a.2.val
  obtain ⟨V, hV, hmem⟩ := fg_polynomial_family_values W hW P
  refine ⟨V, hV, ?_, _, fun j => Complex.exp (β j), fun _ => Complex.exp_ne_zero _, ?_⟩
  · intro x hx b hb u hu
    exact hmem x (hspan (algebraicClosure ℚ ℂ) x hx) ⟨⟨b, hb⟩, ⟨u, hu⟩⟩
  · intro x hx i
    obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hspan ℤ x hx i)
    refine ⟨m, ?_⟩
    rw [← hm, Complex.exp_sum]
    exact Finset.prod_congr rfl fun j _ => by rw [zsmul_eq_mul, Complex.exp_int_mul]

end Q475
