import PositiveTransfer

namespace PositiveTransfer
open MvPolynomial

variable {K F σ : Type} [Field K] [Field F] [Algebra K F]

/-- A disjunction of branches, each listing equations and inequations.
An empty disjunction is false and an empty branch is true. -/
def DNF (L : List (List (MvPolynomial σ K) × List (MvPolynomial σ K)))
    (x : σ → F) : Prop :=
  ∃ c ∈ L, (∀ p ∈ c.1, aeval x p = 0) ∧ ∀ q ∈ c.2, aeval x q ≠ 0

theorem transfer_dnf [IsAlgClosed K] [Finite σ]
    (L : List (List (MvPolynomial σ K) × List (MvPolynomial σ K)))
    (h : ∃ x : σ → F, DNF L x) : ∃ y : σ → K, DNF L y := by
  obtain ⟨x, c, hc, hp, hq⟩ := h
  obtain ⟨y, hy, hz⟩ := transfer_system (F := F) c.1.get c.2.get
    ⟨x, fun i => hp _ (List.get_mem _ i), fun j => hq _ (List.get_mem _ j)⟩
  refine ⟨y, c, hc, ?_, ?_⟩
  · intro p hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmem
    exact hy i
  · intro q hmem
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hmem
    exact hz j

end PositiveTransfer
