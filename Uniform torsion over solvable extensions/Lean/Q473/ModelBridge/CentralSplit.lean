import Mathlib

/-! Splitting a central division algebra over every algebraically closed extension. -/

open scoped TensorProduct

namespace Q473.ModelBridge

section Coordinates

variable {F D L ι : Type} [Field F] [DivisionRing D] [Algebra F D]
  [Field L] [Algebra F L] [DecidableEq ι] (b : Module.Basis ι F L)

private theorem coordLeftMul (x : L ⊗[F] D) (d : D) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft b (((1 : L) ⊗ₜ[F] d) * x) i =
      d * TensorProduct.equivFinsuppOfBasisLeft b x i := by
  induction x with
  | tmul a c =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, mul_smul_comm]
  | add x y hx hy => simp only [mul_add, map_add, Finsupp.add_apply, hx, hy]

private theorem coordRightMul (x : L ⊗[F] D) (d : D) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft b (x * ((1 : L) ⊗ₜ[F] d)) i =
      TensorProduct.equivFinsuppOfBasisLeft b x i * d := by
  induction x with
  | tmul a c =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, smul_mul_assoc]
  | add x y hx hy => simp only [add_mul, map_add, Finsupp.add_apply, hx, hy]

/-- Normalize one nonzero coefficient of an element of minimal support.
Every commutator then loses this coefficient and hence vanishes. -/
private theorem existsCentralCoefficients (I : TwoSidedIdeal (L ⊗[F] D)) (hI : I ≠ ⊥) :
    ∃ y ∈ I, y ≠ 0 ∧ ∀ j, TensorProduct.equivFinsuppOfBasisLeft b y j ∈
      Subalgebra.center F D := by
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := D) b
  obtain ⟨w, hw, hw₀ : w ≠ 0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI)
  obtain ⟨x, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun x : L ⊗[F] D => x ∈ I ∧ x ≠ 0) (fun x => (e x).support) ⟨w, hw, hw₀⟩
  have hex : e x ≠ 0 := fun h => hmin.prop.2 (e.injective (h.trans (map_zero e).symm))
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hex
  let y := x * ((1 : L) ⊗ₜ[F] (e x i)⁻¹)
  have hy : y ∈ I := I.mul_mem_right _ _ hmin.prop.1
  have hcoeff (j : ι) : e y j = e x j * (e x i)⁻¹ := coordRightMul b x _ j
  have hunit : e y i = 1 := (hcoeff i).trans (mul_inv_cancel₀ (Finsupp.mem_support_iff.mp hi))
  refine ⟨y, hy, ?_, ?_⟩
  · intro hy₀
    rw [hy₀, map_zero, Finsupp.zero_apply] at hunit
    exact zero_ne_one hunit
  intro j
  apply Subalgebra.mem_center_iff.mpr
  intro d
  let z := ((1 : L) ⊗ₜ[F] d) * y - y * ((1 : L) ⊗ₜ[F] d)
  have hz (k : ι) : e z k = d * e y k - e y k * d := by
    simp only [z, e, map_sub, Finsupp.sub_apply, coordLeftMul, coordRightMul]
  suffices z = 0 by
    apply sub_eq_zero.mp
    change d * e y j - e y j * d = 0
    rw [← hz j, this, map_zero, Finsupp.zero_apply]
  by_contra hne
  have hzI : z ∈ I := I.sub_mem (I.mul_mem_left _ _ hy) (I.mul_mem_right _ _ hy)
  have hsub : (e z).support ⊆ (e x).support := by
    intro k hk
    apply Finsupp.mem_support_iff.mpr
    intro hk₀
    apply Finsupp.mem_support_iff.mp hk
    simp only [hz, hcoeff, hk₀, zero_mul, mul_zero, sub_self]
  have hback : (e x).support ⊆ (e z).support := hmin.le_of_le ⟨hzI, hne⟩ hsub
  apply Finsupp.mem_support_iff.mp (hback hi)
  rw [hz, hunit, mul_one, one_mul, sub_self]

private theorem scalarOfCentralCoefficients [Algebra.IsCentral F D] (x : L ⊗[F] D)
    (h : ∀ i, TensorProduct.equivFinsuppOfBasisLeft b x i ∈ Subalgebra.center F D) :
    ∃ a : L, x = a ⊗ₜ[F] (1 : D) := by
  choose c hc using fun i => (Algebra.IsCentral.mem_center_iff F).mp (h i)
  refine ⟨∑ i ∈ (TensorProduct.equivFinsuppOfBasisLeft b x).support, c i • b i, ?_⟩
  have hexp := (TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply x
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum] at hexp
  rw [TensorProduct.sum_tmul]
  refine hexp.symm.trans (Finset.sum_congr rfl ?_)
  intro i _
  rw [hc i, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

end Coordinates

private theorem simpleCentralBaseChange (F D L : Type) [Field F] [DivisionRing D]
    [Algebra F D] [Algebra.IsCentral F D] [Field L] [Algebra F L] :
    IsSimpleRing (L ⊗[F] D) := by
  let : Nontrivial (L ⊗[F] D) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left F L D
      (algebraMap F D).injective
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro hI
  let b := Module.Free.chooseBasis F L
  obtain ⟨x, hx, hx₀, h⟩ := existsCentralCoefficients b I hI
  obtain ⟨a, rfl⟩ := scalarOfCentralCoefficients b x h
  have ha : a ≠ 0 := fun ha₀ => hx₀ (by rw [ha₀, TensorProduct.zero_tmul])
  simpa only [Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ ha, one_mul,
    Algebra.TensorProduct.one_def] using I.mul_mem_left (a⁻¹ ⊗ₜ[F] (1 : D)) _ hx

private theorem splitOverClosed (F D L : Type) [Field F] [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] [Algebra.IsCentral F D] [Field L] [Algebra F L] [IsAlgClosed L] :
    ∃ s : ℕ, Module.finrank F D = s ^ 2 ∧
      Nonempty ((L ⊗[F] D) ≃ₐ[L] Matrix (Fin s) (Fin s) L) := by
  let := simpleCentralBaseChange F D L
  obtain ⟨s, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed L (L ⊗[F] D)
  refine ⟨s, ?_, ⟨e⟩⟩
  simpa only [Module.finrank_baseChange, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one, pow_two] using e.toLinearEquiv.finrank_eq

/-- The matrix size is independent of the algebraically closed extension. -/
theorem centralSplit (F D : Type) [Field F] [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] [Algebra.IsCentral F D] :
    ∃ s : ℕ, Module.finrank F D = s ^ 2 ∧
      ∀ (L : Type) [Field L] [Algebra F L] [IsAlgClosed L],
        Nonempty ((L ⊗[F] D) ≃ₐ[L] Matrix (Fin s) (Fin s) L) := by
  obtain ⟨s, hs, _⟩ := splitOverClosed F D (AlgebraicClosure F)
  refine ⟨s, hs, ?_⟩
  intro L _ _ _
  obtain ⟨t, ht, e⟩ := splitOverClosed F D L
  have h : t = s := (sq_eq_sq₀ (Nat.zero_le t) (Nat.zero_le s)).mp (ht.symm.trans hs)
  exact h ▸ e

end Q473.ModelBridge
