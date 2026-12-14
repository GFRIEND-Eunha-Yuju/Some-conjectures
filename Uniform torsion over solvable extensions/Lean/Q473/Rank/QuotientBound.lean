import Mathlib
import Q473.Rank.Obstruction
import Q473.Rank.SplitModel

/-! Uniform prime bound for the integral representation and quotient data of §5. -/
namespace Q473.Rank

/-- The bound is chosen before the prime, the quotient maps and their
coefficient fields. The assumptions on the image concern only the kernel
of the quotient, and the scalar-extension input is a block decomposition. -/
theorem quotient_line_bound {T : Type} [Fintype T] {S D : T → Type}
    [∀ t, Fintype (S t)] [∀ t, Fintype (D t)] [∀ t, DecidableEq (D t)]
    (A : ∀ t, S t → Matrix (D t) (D t) ℤ)
    (hsplit : ∀ t (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : S t → K),
      HasRepeatedBlocks (linComb (A t) x)) (C : ℕ) :
    ∃ B : ℕ, ∀ (ℓ n a : ℕ) (R M P : Type) [CommRing R] [AddCommGroup M] [Module R M]
      [AddCommGroup P] [Module R P] (q : M →ₗ[R] P) (q' : P →ₗ[R] M) (α : M →ₗ[R] P),
      1 < ℓ →
      Function.Injective (fun x : M => (ℓ ^ n) • x) →
      (∀ x, q' (q x) = (ℓ ^ n) • x) →
      (∀ y, q (q' y) = (ℓ ^ n) • y) →
      Nat.card (P ⧸ LinearMap.range α) = ℓ ^ a → ℓ ^ a ≤ C →
      ∀ t (k L I : Type) [Field k] [Field L] [Algebra k L] [CharP L ℓ] [Fintype I]
        (β : I → L) (f : I → I → D t → D t → k),
      (∀ i j, ∃ x : S t → k, ∀ r s, f i j r s = linComb (A t) x r s) →
      ∀ (coords : (M ⧸ multipleLattice R M (ℓ ^ n)) → I × D t → k)
        (out : (M ⧸ multipleLattice R M (ℓ ^ n)) → D t → L),
      Function.Surjective coords →
      (∀ x, out (torsionReduction (ℓ ^ n) (q'.comp α) x) =
        restrictedBlockAction β f (coords x)) →
      ∀ v : D t → L, v ≠ 0 →
      out '' (LinearMap.ker (torsionReduction (ℓ ^ n) q) :
        Set (M ⧸ multipleLattice R M (ℓ ^ n))) = Set.range (fun c : L => fun r => c * v r) →
      ℓ ≤ B := by
  obtain ⟨B, hB⟩ := rankOne_uniform_bound A
    (fun t => no_rankOne_of_split_model (A t) (hsplit t))
  refine ⟨max B C, ?_⟩
  intro ℓ n a R M P _ _ _ _ _ q q' α hℓ hcancel hleft hright hcard hbound
  intro t k L I _ _ _ _ _ β f hf coords out hcoords hact v hv hline
  by_contra! hlarge
  obtain ⟨hBℓ, hCℓ⟩ := max_lt_iff.mp hlarge
  obtain ⟨y, hy⟩ := quotient_line_forces_rankOne q q' α hℓ hcancel hleft hright
    hcard hbound hCℓ (A t) β f hf coords hcoords out hact v hv hline
  exact hB ℓ hBℓ t L y hy

end Q473.Rank
