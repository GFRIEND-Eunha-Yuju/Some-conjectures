import Q473.ModelBridge.GroundToriMatrix

noncomputable section
namespace Q473.ModelBridge

variable {d e f : ℕ}

private theorem map_int_product (M : Matrix (Fin f) (Fin e) ℤ)
    (N : Matrix (Fin e) (Fin d) ℤ) :
    (M * N).map (Int.castRingHom ℚ) =
      M.map (Int.castRingHom ℚ) * N.map (Int.castRingHom ℚ) := by
  ext
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

private theorem map_int_one (d : ℕ) :
    (1 : Matrix (Fin d) (Fin d) ℤ).map (Int.castRingHom ℚ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem torus_equiv_intertwining
    (E : (Fin d → Additive Circle) ≃+ (Fin e → Additive Circle))
    (h : Continuous E) (hi : Continuous E.symm) :
    ∃ R : (Fin d → ℚ) ≃ₗ[ℚ] (Fin e → ℚ),
      ∀ (M : Matrix (Fin d) (Fin d) ℤ) (N : Matrix (Fin e) (Fin e) ℤ),
        (∀ (x : Fin d → Additive Circle) a,
          E (fun i => ∑ j, M i j • x j) a = ∑ b, N a b • E x b) →
        ∀ x, R (Matrix.toLin' (M.map (fun z => (z : ℚ))) x) =
          Matrix.toLin' (N.map (fun z => (z : ℚ))) (R x) := by
  obtain ⟨P, hp⟩ := continuous_torus_matrix_rect E.toAddMonoidHom h
  obtain ⟨Q, hq⟩ := continuous_torus_matrix_rect E.symm.toAddMonoidHom hi
  change ∀ x a, E x a = ∑ b, P a b • x b at hp
  change ∀ x a, E.symm x a = ∑ b, Q a b • x b at hq
  have left : Q * P = 1 := by
    apply torus_matrix_ext_rect
    intro x i
    rw [integral_matrix_sum_mul_rect]
    simp only [← hp, ← hq, AddEquiv.symm_apply_apply]
    simp [Matrix.one_apply, ite_smul]
  have right : P * Q = 1 := by
    apply torus_matrix_ext_rect
    intro x i
    rw [integral_matrix_sum_mul_rect]
    simp only [← hq, ← hp, AddEquiv.apply_symm_apply]
    simp [Matrix.one_apply, ite_smul]
  let R : (Fin d → ℚ) ≃ₗ[ℚ] (Fin e → ℚ) :=
    { toFun := (P.map (Int.castRingHom ℚ)).mulVec
      invFun := (Q.map (Int.castRingHom ℚ)).mulVec
      left_inv x := by
        rw [Matrix.mulVec_mulVec, ← map_int_product, left, map_int_one, Matrix.one_mulVec]
      right_inv x := by
        rw [Matrix.mulVec_mulVec, ← map_int_product, right, map_int_one, Matrix.one_mulVec]
      map_add' x y := by rw [Matrix.mulVec_add]
      map_smul' a x := by rw [Matrix.mulVec_smul]; rfl }
  refine ⟨R, fun M N hMN x => ?_⟩
  have heq : P * M = N * P := by
    apply torus_matrix_ext_rect
    intro y i
    rw [integral_matrix_sum_mul_rect, integral_matrix_sum_mul_rect]
    simpa only [hp] using hMN y i
  change (P.map (Int.castRingHom ℚ)).mulVec ((M.map (Int.castRingHom ℚ)).mulVec x) =
    (N.map (Int.castRingHom ℚ)).mulVec ((P.map (Int.castRingHom ℚ)).mulVec x)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_int_product, ← map_int_product, heq]

end Q473.ModelBridge
