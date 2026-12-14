import Mathlib
import Q473.Rank.Multiplicity
import Q473.Rank.Uniform

/-! Change of basis and the split multiplicity obstruction of Lemma 3. -/

namespace Q473.Rank

variable {ι η K : Type} [Field K]

/-- A nonzero pivot turns the minor identities into an outer product. -/
theorem hasRankOne_outer {M : Matrix ι ι K} (h : hasRankOne M) :
    ∃ u v : ι → K, ∀ i j, M i j = u i * v j := by
  obtain ⟨⟨a, b, hne⟩, hmin⟩ := h
  refine ⟨fun i => M i b, fun j => M a j / M a b, ?_⟩
  intro i j
  rw [← mul_div_assoc]
  exact (eq_div_iff hne).mpr (hmin i a j b)

/-- Left and right multiplication act separately on the two factors. -/
theorem minorsVanish_of_outer_mul [Fintype ι] (P : Matrix η ι K)
    (Q : Matrix ι η K) (M : Matrix ι ι K) (u v : ι → K)
    (h : ∀ i j, M i j = u i * v j) : minorsVanish (P * M * Q) := by
  have hleft (i : η) (j : ι) :
      (P * M) i j = (∑ k, P i k * u k) * v j := by
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [h k j, mul_assoc]
  have hboth (i j : η) :
      (P * M * Q) i j = (∑ k, P i k * u k) * (∑ k, v k * Q k j) := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hleft i k, mul_assoc]
  intro i j k l
  rw [hboth i k, hboth j l, hboth i l, hboth j k]
  ac_rfl

/-- A split injection suffices in the forward direction. -/
theorem hasRankOne_changeBasis [Fintype ι] [Fintype η] [DecidableEq ι]
    (P : Matrix η ι K) (Q : Matrix ι η K) (hQP : Q * P = 1)
    {M : Matrix ι ι K} (h : hasRankOne M) : hasRankOne (P * M * Q) := by
  obtain ⟨u, v, huv⟩ := hasRankOne_outer h
  refine ⟨?_, minorsVanish_of_outer_mul P Q M u v huv⟩
  by_contra! hz
  have hzero : P * M * Q = 0 := Matrix.ext fun i j => hz i j
  have hM : M = 0 := by
    calc
      M = (Q * P) * M * (Q * P) := by rw [hQP, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (P * M * Q) * P := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨i, j, hij⟩ := h.1
  exact hij (congrArg (fun N : Matrix ι ι K => N i j) hM)

/-- The index types of the two bases may differ. -/
theorem hasRankOne_changeBasis_iff [Fintype ι] [Fintype η]
    [DecidableEq ι] [DecidableEq η] (P : Matrix η ι K) (Q : Matrix ι η K)
    (hQP : Q * P = 1) (hPQ : P * Q = 1) (M : Matrix ι ι K) :
    hasRankOne (P * M * Q) ↔ hasRankOne M := by
  refine ⟨fun h => ?_, hasRankOne_changeBasis P Q hQP⟩
  have hback := hasRankOne_changeBasis Q P hPQ h
  have heq : Q * (P * M * Q) * P = (Q * P) * M * (Q * P) := by
    simp only [Matrix.mul_assoc]
  rwa [heq, hQP, Matrix.one_mul, Matrix.mul_one] at hback

/-- If each standard module occurs at least twice in a split basis, no
linear combination represented in this form has rank one. -/
theorem linComb_no_rankOne_of_repeatedBlocks {σ B : Type} [Fintype σ]
    [Fintype ι] [DecidableEq ι] (A : σ → Matrix ι ι ℤ) (x : σ → K)
    {C I : B → Type} [Fintype (Σ b, C b × I b)] [∀ b, Nontrivial (C b)]
    (D : ∀ b, I b → I b → K)
    (P : Matrix (Σ b, C b × I b) ι K) (Q : Matrix ι (Σ b, C b × I b) K)
    (hQP : Q * P = 1)
    (hsplit : P * linComb A x * Q = Matrix.of (repeatedBlocks C D)) :
    ¬ hasRankOne (linComb A x) := by
  intro h
  have hsplitRank := hasRankOne_changeBasis P Q hQP h
  rw [hsplit] at hsplitRank
  obtain ⟨⟨i, j, hij⟩, hmin⟩ := hsplitRank
  have hne : repeatedBlocks C D ≠ 0 := by
    intro hz
    exact hij (congrFun (congrFun hz i) j)
  obtain ⟨a, b, c, d, hminor⟩ := repeatedBlocks_exists_minor hne
  exact hminor (hmin a b c d)

end Q473.Rank
