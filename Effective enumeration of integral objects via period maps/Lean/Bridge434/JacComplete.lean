import JacFactor

namespace Bridge434.Jac

variable {K r n : Type*} [Field K] [Fintype r] [Fintype n]
    [DecidableEq r] [DecidableEq n]
    (G : Matrix r (r ⊕ n) K) (D : Matrix (r ⊕ n) n K)

theorem tangent_block_unit (hd : Function.Injective D.mulVec) (hg : G * D = 0)
    (Y : Matrix n (r ⊕ n) K) (hy : (stack G Y).det ≠ 0) :
    IsUnit (Y * D) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  apply hd
  apply Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det (stack G Y)).mpr (isUnit_iff_ne_zero.mpr hy))
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  funext i
  cases i with
  | inl i =>
    change (G * D).mulVec u i = (G * D).mulVec v i
    rw [hg, Matrix.zero_mulVec, Matrix.zero_mulVec]
  | inr j => exact congrFun huv j

/-- Complete the given tangent columns by the first columns of the
inverse of one accepted stack. The normal block becomes the identity. -/
theorem complete_tangent (hd : Function.Injective D.mulVec) (hg : G * D = 0)
    (Y : Matrix n (r ⊕ n) K) (hy : (stack G Y).det ≠ 0) :
    ∃ C : Matrix (r ⊕ n) (r ⊕ n) K, C.det ≠ 0 ∧
      C.submatrix id Sum.inr = D ∧ (G * C).submatrix id Sum.inl = 1 := by
  let C : Matrix (r ⊕ n) (r ⊕ n) K :=
    Matrix.of fun i => Sum.elim (fun j => (stack G Y)⁻¹ i (.inl j)) (D i)
  have hl : (G * C).submatrix id Sum.inl = 1 := by
    ext i j
    have h := Matrix.mul_nonsing_inv (stack G Y) (isUnit_iff_ne_zero.mpr hy)
    have he := congrArg (fun B : Matrix (r ⊕ n) (r ⊕ n) K => B (.inl i) (.inl j)) h
    change (G * C).submatrix id Sum.inl i j =
      (1 : Matrix (r ⊕ n) (r ⊕ n) K) (.inl i) (.inl j) at he
    simpa only [Matrix.one_apply, Sum.inl.injEq] using he
  have hz : ∀ i j, (G * C) i (.inr j) = 0 :=
    fun i j => congrArg (fun B : Matrix r n K => B i j) hg
  refine ⟨C, ?_, rfl, hl⟩
  have ht := Matrix.det_mul (stack G Y) C
  rw [stack_mul, det_stack_zero _ _ hz, hl, Matrix.det_one, one_mul] at ht
  intro hc
  rw [hc, mul_zero] at ht
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (tangent_block_unit G D hd hg Y hy)).ne_zero ht

theorem tangent_det_factor (hd : Function.Injective D.mulVec) (hg : G * D = 0)
    (hne : ∃ Y : Matrix n (r ⊕ n) K, (stack G Y).det ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ Y : Matrix n (r ⊕ n) K,
      (stack G Y).det = c * (Y * D).det := by
  obtain ⟨Y, hy⟩ := hne
  obtain ⟨C, hc, he, _⟩ := complete_tangent G D hd hg Y hy
  subst D
  have hz : ∀ i j, (G * C) i (.inr j) = 0 :=
    fun i j => congrArg (fun B : Matrix r n K => B i j) hg
  exact det_factor_nonzero G C hc hz ⟨Y, hy⟩

end Bridge434.Jac
