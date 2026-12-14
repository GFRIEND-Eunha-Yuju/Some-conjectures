import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Rank

namespace Q473.CountBridge

universe u v

/-- A nonzero coefficient in a finitely generated domain survives at a closed
point whose residue field is finite over the base field. -/
theorem exists_finite_specialization (k : Type u) [Field k]
    {A : Type v} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (d : A) (hd : d ≠ 0) :
    ∃ (L : Type v) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (φ : A →ₐ[k] L), φ d ≠ 0 := by
  have hJ : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have havoid : ∃ m : Ideal A, m.IsMaximal ∧ d ∉ m := by
    by_contra h
    have hmem : d ∈ (⊥ : Ideal A).jacobson := by
      rw [Ideal.jacobson, Ideal.mem_sInf]
      intro m hm
      exact Classical.byContradiction fun hn => h ⟨m, hm.2, hn⟩
    rw [isJacobsonRing_iff_prime_eq.mp hJ ⊥ (by infer_instance),
      Ideal.mem_bot] at hmem
    exact hd hmem
  obtain ⟨m, hm, hdm⟩ := havoid
  let := Ideal.Quotient.field m
  refine ⟨A ⧸ m, inferInstance, inferInstance,
    finite_of_finite_type_of_isJacobsonRing k (A ⧸ m), Ideal.Quotient.mkₐ k m, ?_⟩
  exact fun he => hdm (Ideal.Quotient.eq_zero_iff_mem.mp he)

section Family

variable (k : Type u) [Field k] {A : Type v} [CommRing A] [IsDomain A]
  [Algebra k A] [Algebra.FiniteType k A] {ι : Type*} [Fintype ι]

/-- All the prescribed nonvanishings can be imposed at the same closed point. -/
theorem exists_finite_specialization_family (d : ι → A) (hd : ∀ i, d i ≠ 0) :
    ∃ (L : Type v) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (φ : A →ₐ[k] L), ∀ i, φ (d i) ≠ 0 := by
  obtain ⟨L, hL, hA, hfin, φ, hφ⟩ :=
    exists_finite_specialization k (∏ i, d i)
      (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  rw [map_prod, Finset.prod_ne_zero_iff] at hφ
  exact ⟨L, hL, hA, hfin, φ, fun i => hφ i (Finset.mem_univ i)⟩

/-- A single specialization preserves the zero pattern of a finite list. -/
theorem exists_finite_specialization_zero_iff (d : ι → A) :
    ∃ (L : Type v) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (φ : A →ₐ[k] L), ∀ i, φ (d i) = 0 ↔ d i = 0 := by
  classical
  obtain ⟨L, hL, hA, hfin, φ, hφ⟩ :=
    exists_finite_specialization_family k (fun i => if d i = 0 then 1 else d i)
      (by intro i; split <;> simp_all)
  refine ⟨L, hL, hA, hfin, φ, fun i => ⟨?_, ?_⟩⟩
  · intro he
    by_contra hn
    exact hφ i (by rw [ite_eq_right hn]; exact he)
  · intro he
    rw [he, map_zero]

/-- For square matrices of possibly different sizes, one closed point preserves
the vanishing of every determinant and the full rank of every nonsingular matrix. -/
theorem exists_finite_specialization_det {n : ι → ℕ}
    (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) A) :
    ∃ (L : Type v) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (φ : A →ₐ[k] L), ∀ i,
        ((φ.mapMatrix (M i)).det = 0 ↔ (M i).det = 0) ∧
        ((M i).det ≠ 0 → (φ.mapMatrix (M i)).rank = n i) := by
  obtain ⟨L, hL, hA, hfin, φ, hφ⟩ :=
    exists_finite_specialization_zero_iff k (fun i => (M i).det)
  refine ⟨L, hL, hA, hfin, φ, ?_⟩
  intro i
  have hdet : (φ.mapMatrix (M i)).det = 0 ↔ (M i).det = 0 := by
    rw [← φ.map_det]
    exact hφ i
  refine ⟨hdet, fun h => ?_⟩
  exact (Matrix.rank_of_det_ne_zero (mt hdet.mp h)).trans (Fintype.card_fin _)

/-- A specified nonzero maximal minor witnesses full column rank after
specialization, simultaneously for all the rectangular matrices in the family. -/
theorem exists_finite_specialization_full_column_rank {m n : Type*}
    [Fintype n] [DecidableEq n] (M : ι → Matrix m n A) (row : ι → n → m)
    (hM : ∀ i, ((M i).submatrix (row i) id).det ≠ 0) :
    ∃ (L : Type v) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (φ : A →ₐ[k] L), ∀ i, ((M i).map φ).rank = Fintype.card n := by
  obtain ⟨L, hL, hA, hfin, φ, hφ⟩ :=
    exists_finite_specialization_family k
      (fun i => ((M i).submatrix (row i) id).det) hM
  refine ⟨L, hL, hA, hfin, φ, ?_⟩
  intro i
  have hdet : (((M i).map φ).submatrix (row i) id).det ≠ 0 := by
    have he := φ.toRingHom.map_det_submatrix (M i) (row i) id
    exact fun hz => hφ i (he.trans hz)
  exact le_antisymm (Matrix.rank_le_card_width _)
    ((Matrix.rank_of_det_ne_zero hdet).symm.le.trans
      (Matrix.rank_submatrix_le _ (row i) id))

end Family

/-- A tuple in an arbitrary extension field, for example the complex numbers,
specializes to a finite extension preserving every polynomial relation and
any prescribed finite list of inequations over the base. -/
theorem exists_finite_specialization_polynomials {k : Type u} [Field k]
    {C : Type v} [Field C] [Algebra k C] {σ ι : Type*} [Finite σ] [Fintype ι]
    (x : σ → C) (P : ι → MvPolynomial σ k)
    (hP : ∀ i, MvPolynomial.aeval x (P i) ≠ 0) :
    ∃ (L : Type v) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (z : σ → L),
      (∀ p : MvPolynomial σ k, MvPolynomial.aeval x p = 0 →
        MvPolynomial.aeval z p = 0) ∧
      (∀ i, MvPolynomial.aeval z (P i) ≠ 0) := by
  let A := Algebra.adjoin k (Set.range x)
  have : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range x)
  let y : σ → A := fun i => ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have hy (p : MvPolynomial σ k) :
      MvPolynomial.aeval y p = 0 ↔ MvPolynomial.aeval x p = 0 := by
    have hv : A.val (MvPolynomial.aeval y p) = MvPolynomial.aeval x p :=
      MvPolynomial.comp_aeval_apply y A.val p
    rw [← hv]
    exact ⟨fun h => by rw [h, map_zero], fun h => Subtype.ext h⟩
  obtain ⟨L, hL, hA, hfin, φ, hφ⟩ :=
    exists_finite_specialization_family k (fun i => MvPolynomial.aeval y (P i))
      (fun i => mt (hy (P i)).mp (hP i))
  refine ⟨L, hL, hA, hfin, φ ∘ y, ?_, ?_⟩
  · intro p hp
    exact (MvPolynomial.comp_aeval_apply y φ p).symm.trans
      ((congrArg φ ((hy p).mpr hp)).trans (map_zero φ))
  · intro i he
    exact hφ i ((MvPolynomial.comp_aeval_apply y φ (P i)).trans he)

end Q473.CountBridge
