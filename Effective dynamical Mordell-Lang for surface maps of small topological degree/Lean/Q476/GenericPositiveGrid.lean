import Q476.GeomGenericDegree
import Q476.GeomFunctionField
import Q476.GeomFinitePowers

namespace Q476.GenericPositiveGrid

open GeomProjection
open scoped Pointwise

variable {L E : Type*} [Field L] [Field E] [Algebra L E]

/-- The degree-one space already contains a transcendence basis. -/
private theorem pair (A : Submodule L E) (gen : functionField A = ⊤)
    (dim : Algebra.trdeg L E = 2) :
    ∃ x : Fin 2 → E, AlgebraicIndependent L x ∧ ∀ i, x i ∈ A := by
  let S := Algebra.adjoin L (A : Set E)
  have top : IntermediateField.adjoin L (S : Set E) = ⊤ := by
    apply top_le_iff.mp
    rw [← gen, GeomFunctionField.functionField_eq_adjoin]
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    exact IntermediateField.subset_adjoin L (S : Set E) (Algebra.subset_adjoin hx)
  letI : IsFractionRing S E := GeomGenericDegree.fraction S top
  letI : Algebra.IsAlgebraic S E := IsLocalization.isAlgebraic E (nonZeroDivisors S)
  obtain ⟨t, sub, ht⟩ := exists_isTranscendenceBasis_subset (R := L) (A : Set E)
  have card : Cardinal.mk t = 2 := ht.cardinalMk_eq_trdeg.trans dim
  obtain ⟨e⟩ := (Cardinal.mk_eq_nat_iff (α := t) (n := 2)).mp (by norm_num; exact card)
  exact ⟨fun i => (e.symm i).val, ht.1.comp e.symm e.symm.injective,
    fun i => sub (e.symm i).property⟩

private theorem grid (x : Fin 2 → E) (hx : AlgebraicIndependent L x) (n : ℕ) :
    LinearIndependent L (fun p : Fin n × Fin n => x 0 ^ p.1.val * x 1 ^ p.2.val) := by
  let e : Fin n × Fin n → (Fin 2 →₀ ℕ) := fun p =>
    Finsupp.single 0 p.1.val + Finsupp.single 1 p.2.val
  have inj : Function.Injective e := by
    intro p q h
    apply Prod.ext
    · apply Fin.ext
      simpa [e, Finsupp.single_apply] using congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
    · apply Fin.ext
      simpa [e, Finsupp.single_apply] using congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
  have hind := (MvPolynomial.basisMonomials (Fin 2) L).linearIndependent.comp e inj
  have polynomial :
      ((MvPolynomial.basisMonomials (Fin 2) L : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) L) ∘ e) =
      (fun p : Fin n × Fin n => MvPolynomial.X 0 ^ p.1.val * MvPolynomial.X 1 ^ p.2.val) := by
    funext p
    rw [Function.comp_apply, MvPolynomial.coe_basisMonomials]
    simp only [e, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [polynomial] at hind
  have hmap := hind.map' (MvPolynomial.aeval x : MvPolynomial (Fin 2) L →ₐ[L] E).toLinearMap
    (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp hx))
  simpa only [Function.comp_def, AlgHom.toLinearMap_apply, map_mul, map_pow,
    MvPolynomial.aeval_X] using hmap

/-- The square of exponents below n gives n² independent elements in degree 2n. -/
theorem lower (A : Submodule L E) [FiniteDimensional L A] (oneA : (1 : E) ∈ A)
    (gen : functionField A = ⊤) (dim : Algebra.trdeg L E = 2) (n : ℕ) :
    n*n ≤ Module.finrank L ↥(A ^ (2*n)) := by
  obtain ⟨x, hx, mem⟩ := pair A gen dim
  have powers (i : Fin 2) (m : ℕ) : x i ^ m ∈ A ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact Submodule.mul_mem_mul ih (mem i)
  let v : Fin n × Fin n → ↥(A ^ (2*n)) := fun p =>
    ⟨x 0 ^ p.1.val * x 1 ^ p.2.val,
      GeomProjection.pow_mono A oneA (show p.1.val + p.2.val ≤ 2*n by omega)
        (GeomProjection.pow_mul A _ _ _ (powers 0 p.1.val) _ (powers 1 p.2.val))⟩
  have hli : LinearIndependent L v :=
    LinearIndependent.of_comp (A ^ (2*n)).subtype (grid x hx n)
  letI := GeomFinitePowers.finite_pow A (2*n)
  simpa using hli.fintype_card_le_finrank

end Q476.GenericPositiveGrid
