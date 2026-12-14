import Mathlib
import Q473.Rank.Lattice
import Q473.Rank.Transfer

/-! The quotient isogeny produces the line obstruction in coordinates. -/
namespace Q473.Rank

variable {R M P : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P]

theorem image_of_kernel_in_coordinates {Y Z : Type} (f : M →ₗ[R] M) (q : M →ₗ[R] P)
    (heq : LinearMap.range f = LinearMap.ker q)
    (coords : M → Y) (hcoords : Function.Surjective coords)
    (out : M → Z) (action : Y → Z)
    (hact : ∀ x, out (f x) = action (coords x)) :
    out '' (LinearMap.ker q : Set M) = Set.range action := by
  rw [← heq]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    exact ⟨coords y, (hact y).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hcoords y
    exact ⟨f x, LinearMap.mem_range_self f x, hact x⟩

variable {σ N I k L : Type} [Fintype σ] [Fintype I] [Fintype N]
  [Field k] [Field L] [Algebra k L]

/-- The block data and the kernel are stated for distinct maps. The equality
of the two images follows from the integral isogeny identities. -/
theorem quotient_line_forces_rankOne {ℓ n C a : ℕ} (q : M →ₗ[R] P)
    (q' : P →ₗ[R] M) (α : M →ₗ[R] P) (hℓ : 1 < ℓ)
    (hcancel : Function.Injective (fun x : M => (ℓ ^ n) • x))
    (hleft : ∀ x, q' (q x) = (ℓ ^ n) • x) (hright : ∀ y, q (q' y) = (ℓ ^ n) • y)
    (hcard : Nat.card (P ⧸ LinearMap.range α) = ℓ ^ a) (hbound : ℓ ^ a ≤ C)
    (hlarge : C < ℓ)
    (A : σ → Matrix N N ℤ) (β : I → L) (f : I → I → N → N → k)
    (hf : ∀ i j, ∃ x : σ → k, ∀ r s, f i j r s = linComb A x r s)
    (coords : (M ⧸ multipleLattice R M (ℓ ^ n)) → I × N → k)
    (hcoords : Function.Surjective coords)
    (out : (M ⧸ multipleLattice R M (ℓ ^ n)) → N → L)
    (hact : ∀ x, out (torsionReduction (ℓ ^ n) (q'.comp α) x) =
      restrictedBlockAction β f (coords x))
    (v : N → L) (hv : v ≠ 0)
    (hline : out '' (LinearMap.ker (torsionReduction (ℓ ^ n) q) :
      Set (M ⧸ multipleLattice R M (ℓ ^ n))) = Set.range (fun c : L => fun r => c * v r)) :
    ∃ y : σ → L, hasRankOne (linComb A y) := by
  have heq := reduced_image_eq_of_lt q q' α hℓ hcancel hleft hright hcard hbound hlarge
  have him := image_of_kernel_in_coordinates _ _ heq coords hcoords out
    (restrictedBlockAction β f) hact
  exact line_forces_rankOne A β f hf v hv (him.symm.trans hline)

/-- A possible prime is bounded by the larger of the two uniform bounds. -/
theorem prime_bound_of_rankOne {T : Type} [Fintype T] {S D : T → Type}
    [∀ t, Fintype (S t)] [∀ t, Fintype (D t)]
    (A : ∀ t, S t → Matrix (D t) (D t) ℤ)
    (h : ∀ t (K : Type) [Field K] [CharZero K] (x : S t → K),
      ¬ hasRankOne (linComb (A t) x)) (C : ℕ) :
    ∃ B : ℕ, ∀ p : ℕ,
      (C < p → ∃ (t : T) (K : Type) (inst : Field K),
        letI := inst
        CharP K p ∧ ∃ x : S t → K, hasRankOne (linComb (A t) x)) → p ≤ B := by
  obtain ⟨B, hB⟩ := rankOne_uniform_bound A h
  refine ⟨max C B, ?_⟩
  intro p hp
  by_contra! hlarge
  obtain ⟨hC, hbound⟩ := max_lt_iff.mp hlarge
  obtain ⟨t, K, inst, hK, x, hx⟩ := hp hC
  letI := inst
  letI : CharP K p := hK
  exact hB p hbound t K x hx

end Q473.Rank
