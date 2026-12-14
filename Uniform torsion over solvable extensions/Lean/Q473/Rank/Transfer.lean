import Mathlib
import Q473.Rank.Columns
import Q473.Rank.Uniform

/-! Transfer from integral matrix models to the line obstruction in §5. -/
namespace Q473.Rank

variable {σ N I k L : Type} [Fintype σ] [Fintype I] [Fintype N]
  [Field k] [Field L] [Algebra k L]

theorem weightedBlock_representation (A : σ → Matrix N N ℤ)
    (β : I → L) (f : I → I → N → N → k)
    (hf : ∀ i j, ∃ x : σ → k, ∀ a b, f i j a b = linComb A x a b)
    (j : I) :
    ∃ y : σ → L, ∀ a b, weightedBlock β f j a b = linComb A y a b := by
  choose x hx using hf
  refine ⟨fun s => ∑ i, β i * algebraMap k L (x i j s), ?_⟩
  intro a b
  simp only [weightedBlock, hx, linComb_apply, map_sum, map_mul, map_intCast,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem line_forces_rankOne (A : σ → Matrix N N ℤ)
    (β : I → L) (f : I → I → N → N → k)
    (hf : ∀ i j, ∃ x : σ → k, ∀ a b, f i j a b = linComb A x a b)
    (v : N → L) (hv : v ≠ 0)
    (himage : Set.range (restrictedBlockAction β f) =
      Set.range (fun c : L => fun a => c * v a)) :
    ∃ y : σ → L, hasRankOne (linComb A y) := by
  obtain ⟨j, ⟨a, b, hne⟩, hmin⟩ := exists_weightedBlock_rank_one β f v hv himage
  obtain ⟨y, hy⟩ := weightedBlock_representation A β f hf j
  refine ⟨y, ⟨a, b, ?_⟩, ?_⟩
  · rw [← hy]
    exact hne
  · intro r s t u
    simpa only [hy] using hmin r s t u

/-- For a finite list of integral models, the bound works for every extension
field, all numbers of blocks, and every choice of restriction coefficients. -/
theorem uniform_no_line {T : Type} [Fintype T] {S D : T → Type}
    [∀ t, Fintype (S t)] [∀ t, Fintype (D t)]
    (A : ∀ t, S t → Matrix (D t) (D t) ℤ)
    (h : ∀ t (K : Type) [Field K] [CharZero K] (x : S t → K),
      ¬ hasRankOne (linComb (A t) x)) :
    ∃ B : ℕ, ∀ p : ℕ, B < p → ∀ t (F E J : Type) [Field F] [Field E] [Algebra F E]
      [CharP E p] [Fintype J] (β : J → E) (f : J → J → D t → D t → F),
      (∀ i j, ∃ x : S t → F, ∀ a b, f i j a b = linComb (A t) x a b) →
      ∀ v : D t → E, v ≠ 0 →
        Set.range (restrictedBlockAction β f) ≠
          Set.range (fun c : E => fun a => c * v a) := by
  obtain ⟨B, hB⟩ := rankOne_uniform_bound A h
  refine ⟨B, ?_⟩
  intro p hp t F E J _ _ _ _ _ β f hf v hv himage
  obtain ⟨x, hx⟩ := line_forces_rankOne (A t) β f hf v hv himage
  exact hB p hp t E x hx

end Q473.Rank
