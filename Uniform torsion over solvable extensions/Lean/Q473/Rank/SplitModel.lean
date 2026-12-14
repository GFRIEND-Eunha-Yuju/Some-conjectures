import Mathlib
import Q473.Rank.ChangeBasis
import Q473.Rank.Transfer

/-! The geometric multiplicity input is needed only after algebraic closure. -/
namespace Q473.Rank

variable {σ ι : Type} [Fintype σ] [Fintype ι]

theorem hasRankOne_scalar_extension {K L : Type} [Field K] [Field L]
    (φ : K →+* L) (A : σ → Matrix ι ι ℤ) (x : σ → K)
    (h : hasRankOne (linComb A x)) : hasRankOne (linComb A (φ ∘ x)) := by
  have hmap (i j : ι) : linComb A (φ ∘ x) i j = φ (linComb A x i j) := by
    simp only [linComb_apply, Function.comp_apply, map_sum, map_mul, map_intCast]
  obtain ⟨⟨u, v, huv⟩, hmin⟩ := h
  refine ⟨⟨u, v, ?_⟩, ?_⟩
  · rw [hmap]
    exact fun hz => huv (φ.injective (hz.trans (map_zero φ).symm))
  · intro i j k l
    simp only [hmap, ← map_mul, hmin i j k l]

/-- Blocks of different sizes and a separate decomposition for each scalar
combination are permitted. -/
def HasRepeatedBlocks {K : Type} [Field K] [DecidableEq ι] (M : Matrix ι ι K) : Prop :=
  ∃ (B : Type) (C I : B → Type) (fin : Fintype (Σ b, C b × I b))
    (D : ∀ b, I b → I b → K) (P : Matrix (Σ b, C b × I b) ι K)
    (Q : Matrix ι (Σ b, C b × I b) K),
    letI := fin
    (∀ b, Nontrivial (C b)) ∧ Q * P = 1 ∧ P * M * Q = Matrix.of (repeatedBlocks C D)

theorem no_rankOne_of_split_model [DecidableEq ι] (A : σ → Matrix ι ι ℤ)
    (h : ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (y : σ → L),
      HasRepeatedBlocks (linComb A y))
    (K : Type) [Field K] [CharZero K] (x : σ → K) :
    ¬ hasRankOne (linComb A x) := by
  intro hx
  have hL := hasRankOne_scalar_extension (algebraMap K (AlgebraicClosure K)) A x hx
  obtain ⟨B, C, I, fin, D, P, Q, copies, hQP, hsplit⟩ :=
    h (AlgebraicClosure K) ((algebraMap K (AlgebraicClosure K)) ∘ x)
  letI := fin
  letI : ∀ b, Nontrivial (C b) := copies
  exact linComb_no_rankOne_of_repeatedBlocks A _ D P Q hQP hsplit hL

theorem split_models_uniform_no_line {T : Type} [Fintype T] {S D : T → Type}
    [∀ t, Fintype (S t)] [∀ t, Fintype (D t)] [∀ t, DecidableEq (D t)]
    (A : ∀ t, S t → Matrix (D t) (D t) ℤ)
    (h : ∀ t (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : S t → K),
      HasRepeatedBlocks (linComb (A t) x)) :
    ∃ B : ℕ, ∀ p : ℕ, B < p → ∀ t (F E J : Type) [Field F] [Field E] [Algebra F E]
      [CharP E p] [Fintype J] (β : J → E) (f : J → J → D t → D t → F),
      (∀ i j, ∃ x : S t → F, ∀ a b, f i j a b = linComb (A t) x a b) →
      ∀ v : D t → E, v ≠ 0 →
        Set.range (restrictedBlockAction β f) ≠
          Set.range (fun c : E => fun a => c * v a) :=
  uniform_no_line A (fun t => no_rankOne_of_split_model (A t) (h t))

end Q473.Rank
