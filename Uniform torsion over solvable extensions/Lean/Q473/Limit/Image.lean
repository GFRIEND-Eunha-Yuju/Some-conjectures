import Mathlib
import Q473.Limit.Lattice
import Q473.Limit.Rational

/-! Identification of the rational image of one limit endomorphism. -/

namespace Q473.Limit

open Filter
open scoped Topology Pointwise

variable {K V F : Type*} [Field K] [TopologicalSpace K]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]
  [Module K V] [ContinuousSMul K V] [TopologicalSpace F] [CompactSpace F]

/-- A compact family of lattice endomorphisms with uniform two-sided bounds on
the thickenings of W contains a map with rational image exactly W. -/
theorem exists_exact_rational_image
    (T : Set V) (W : Submodule K V) (ℓ : K)
    (hT : IsCompact T) (hopen : T ∈ 𝓝 (0 : V))
    (hclosed : IsClosed ((W : Set V) ∩ T)) (hstable : ∀ v ∈ T, ℓ • v ∈ T)
    (hne : ℓ ≠ 0) (hℓ : Tendsto (fun k : ℕ => ℓ ^ k) atTop (𝓝 0))
    (f : F → V →ₗ[K] V) (ev : F → ↥T → ↥T)
    (hev : Continuous (Function.uncurry ev))
    (heval : ∀ u t, (ev u t : V) = f u (t : V))
    (a b : ℕ) (c : ↥T → ↥T) (hc : ∀ t, (c t : V) = ℓ ^ b • (t : V))
    (h : ∀ k : ℕ, a ≤ k →
      ∃ u, c '' ((Subtype.val : ↥T → V) ⁻¹' (((W : Set V) ∩ T) + (ℓ ^ k) • T))
              ⊆ Set.range (ev u) ∧
        Set.range (ev u) ⊆ (Subtype.val : ↥T → V) ⁻¹' (((W : Set V) ∩ T) + (ℓ ^ k) • T)) :
    ∃ u, LinearMap.range (f u) = W := by
  letI : CompactSpace ↥T := isCompact_iff_compactSpace.mp hT
  have hspan : ∀ v : V, ∃ d : K, d ≠ 0 ∧ d • v ∈ T := by
    intro v
    have hv : Tendsto (fun k : ℕ => ℓ ^ k • v) atTop (𝓝 (0 : V)) := by
      simpa only [zero_smul] using hℓ.smul (tendsto_const_nhds (x := v))
    obtain ⟨k, hk⟩ := (show ∀ᶠ k : ℕ in atTop, ℓ ^ k • v ∈ T from hv hopen).exists
    exact ⟨ℓ ^ k, pow_ne_zero _ hne, hk⟩
  have hsmall := eventually_pow_smul_subset_of_isCompact hT hℓ
  obtain ⟨u, hlo, hup⟩ := exists_lattice_sandwich_of_tail ev hev _
    (isClosed_subtype_thickening T W ℓ hT hclosed)
    (antitone_subtype_thickening T W ℓ hstable) _
    (iInter_subtype_thickening_eq T W ℓ (mem_of_mem_nhds hopen) hclosed hsmall)
    c a h
  exact ⟨u, range_eq_of_subtype_sandwich T W (f u) (pow_ne_zero b hne) hspan
    (ev u) c (heval u) hc hlo hup⟩

end Q473.Limit
