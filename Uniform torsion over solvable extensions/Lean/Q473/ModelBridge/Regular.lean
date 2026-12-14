import Q473.Rank.CMCriterion

/-! Column decomposition for the left action on rectangular matrices. -/
namespace Q473.ModelBridge

open Q473.Rank

variable {B K ι : Type} [Field K]

/-- The copy number and the column number index the standard modules. -/
def regularColumns (I : B → Type) (t s : B → ℕ) :
    (∀ b, Fin (t b) → Matrix (I b) (Fin (s b)) K) ≃ₗ[K]
      ((Σ b, (Fin (t b) × Fin (s b)) × I b) → K) where
  toFun X x := X x.1 x.2.1.1 x.2.2 x.2.1.2
  invFun v b u := Matrix.of fun i j => v ⟨b, (u, j), i⟩
  left_inv X := by rfl
  right_inv v := by rfl
  map_add' X Y := by rfl
  map_smul' a X := by rfl

theorem regularColumns_mul (I : B → Type) [∀ b, Fintype (I b)] (t s : B → ℕ)
    (D : ∀ b, Matrix (I b) (I b) K)
    (X : ∀ b, Fin (t b) → Matrix (I b) (Fin (s b)) K)
    (b : B) (u : Fin (t b) × Fin (s b)) (i : I b) :
    regularColumns I t s (fun c r => D c * X c r) ⟨b, u, i⟩ =
      ∑ j, D b i j * regularColumns I t s X ⟨b, u, j⟩ :=
  rfl

private theorem conjugate_columns [Fintype ι] [DecidableEq ι]
    {C I : B → Type} [∀ b, Fintype (I b)] [Fintype (Σ b, C b × I b)]
    (M : Matrix ι ι K) (D : ∀ b, Matrix (I b) (I b) K)
    (f : (ι → K) ≃ₗ[K] ((Σ b, C b × I b) → K))
    (h : ∀ (v : ι → K) (b : B) (u : C b) (i : I b),
      f (M.mulVec v) ⟨b, u, i⟩ = ∑ j, D b i j * f v ⟨b, u, j⟩) :
    ∃ (P : Matrix (Σ b, C b × I b) ι K) (Q : Matrix ι (Σ b, C b × I b) K),
      Q * P = 1 ∧ P * M * Q = Matrix.of (repeatedBlocks C (fun b i j => D b i j)) := by
  classical
  refine ⟨LinearMap.toMatrix' f.toLinearMap, LinearMap.toMatrix' f.symm.toLinearMap, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact LinearMap.ext fun v => f.symm_apply_apply v
  · apply Matrix.ext
    rintro ⟨b, u, i⟩ ⟨c, w, k⟩
    have heq := h (f.symm (Pi.single ⟨c, w, k⟩ 1)) b u i
    rw [LinearEquiv.apply_symm_apply] at heq
    rw [← LinearMap.toMatrix'_toLin' (LinearMap.toMatrix' f.toLinearMap * M *
      LinearMap.toMatrix' f.symm.toLinearMap), LinearMap.toMatrix'_apply,
      Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix',
      Matrix.toLin'_toMatrix', LinearMap.comp_apply, LinearMap.comp_apply]
    change f (M.mulVec (f.symm (Pi.single ⟨c, w, k⟩ 1))) ⟨b, u, i⟩ = _
    rw [heq]
    by_cases hbc : b = c
    · subst c
      by_cases huw : u = w
      · subst w
        simp [repeatedBlocks, Pi.single_apply]
      · simp [repeatedBlocks, huw]
    · simp [repeatedBlocks, hbc]

/-- A decomposition into rectangular left modules produces the repeated
blocks in a suitable basis for the given endomorphism. -/
theorem regular_hasRepeatedBlocks [Fintype B] [Fintype ι] [DecidableEq ι]
    (I : B → Type) [∀ b, Fintype (I b)] (t s : B → ℕ)
    (hmult : ∀ b, 1 < t b * s b)
    (M : Matrix ι ι K) (D : ∀ b, Matrix (I b) (I b) K)
    (e : (ι → K) ≃ₗ[K] (∀ b, Fin (t b) → Matrix (I b) (Fin (s b)) K))
    (h : ∀ (v : ι → K) (b : B) (u : Fin (t b)), e (M.mulVec v) b u = D b * e v b u) :
    HasRepeatedBlocks M := by
  classical
  let C := fun b => Fin (t b) × Fin (s b)
  have hc (b : B) : Nontrivial (C b) := by
    apply Fintype.one_lt_card_iff_nontrivial.mp
    simpa [C, Fintype.card_prod] using hmult b
  obtain ⟨P, Q, hQP, hsplit⟩ := conjugate_columns (C := C) M D
    (e.trans (regularColumns I t s)) (by
      intro v b u i
      have ha : e (M.mulVec v) = fun c r => D c * e v c r := funext fun c => funext (h v c)
      rw [LinearEquiv.trans_apply, ha]
      exact regularColumns_mul I t s D (e v) b u i)
  exact ⟨B, C, I, inferInstance, (fun b i j => D b i j), P, Q, hc, hQP, hsplit⟩

end Q473.ModelBridge
