import Mathlib
import Q473.Limit.IsogenyInput
import Q473.Limit.PadicDepth
import Q473.Limit.PadicExtension

/-! The fixed-prime statement for families with a common integral model. -/

namespace Q473.Limit

open Q473.Rank

/-- The hypotheses on the family concern only the original groups. The
isogeny degree bound is uniform over an arbitrary number of levels once
the number of copies and the index bound are fixed. -/
theorem fixed_prime_depth_bound
    {p : ℕ} [Fact p.Prime] {N σ : Type} [Fintype N] [Fintype σ] [DecidableEq N]
    (A : σ → Matrix N N ℤ)
    (hsplit : ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (y : σ → F),
      HasRepeatedBlocks (linComb A y))
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [MulAction G ↥(padicLattice p N)] [ContinuousSMul G ↥(padicLattice p N)]
    [FaithfulSMul G ↥(padicLattice p N)]
    (M : G → N → N → ℚ_[p])
    (hact : ∀ (g : G) (x : ↥(padicLattice p N)) (a : N),
      (g • x : ↥(padicLattice p N)).val a = ∑ b, M g a b * x.val b)
    (family : Set (Subgroup G))
    (hiso : ∀ r B : ℕ, letI := padicBlockAction p N G r;
      ∃ C : ℕ, ∀ H ∈ family, ∀ U : Subgroup G, U ≤ H →
      0 < U.relIndex H → U.relIndex H ≤ B →
      ∀ (W : Submodule ℚ_[p] (Fin r × N → ℚ_[p])) (k : ℕ),
      let S := thickening (padicLattice p (Fin r × N)) W (p : ℚ_[p]) k
      (∀ g ∈ U, Set.MapsTo (g • ·) S S) → HasIsogenyData A S k C)
    (h : ℕ) :
    ∃ B : ℕ, ∀ H ∈ family, ∀ x : ↥(padicLattice p N), padicReduction p N 1 x ≠ 0 →
      ∀ n : ℕ, (∀ g ∈ Subgroup.derivedSeries H h,
        padicReduction p N n ((g : G) • x) = padicReduction p N n x) → n ≤ B := by
  obtain ⟨τ, hM, hcont⟩ := exists_padic_extension_action M hact
  have hc : Continuous (algebraMap ℤ_[p] ℚ_[p]) :=
    PadicInt.isOpenEmbedding_coe.continuous
  refine uniform_depth_of_padic_integral_model A hsplit (algebraMap ℤ_[p] ℚ_[p])
    hc τ M hM hcont hact (fun _ => padicLattice_preserved A) family ?_ h
  intro r W B
  obtain ⟨C, hC⟩ := hiso r B
  refine ⟨Nat.log p C, ?_⟩
  intro H hH U hU hpos hindex k S hstable
  exact image_bounds_of_padic_isogeny A S k C
    (hC H hH U hU hpos hindex W k hstable)

end Q473.Limit
