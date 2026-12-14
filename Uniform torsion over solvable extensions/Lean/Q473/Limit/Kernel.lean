import Mathlib

/-! Reduction of congruence subgroups and transfer of invariant lattices in §6. -/

namespace Q473.Limit

variable {G A K : Type*} [Group G] [Group A] [Group K]

/-- A lift with the same reduction as an element of the coarse kernel
also lies in that kernel. -/
theorem map_inf_ker_le (H J : Subgroup G) (ρa : G →* A) (ρk : G →* K)
    (hker : ρk.ker ≤ ρa.ker) (hmap : H.map ρk ≤ J.map ρk) :
    (H ⊓ ρa.ker).map ρk ≤ (J ⊓ ρa.ker).map ρk := by
  intro y hy
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hy
  obtain ⟨j, hj, heq⟩ := Subgroup.mem_map.mp
    (hmap (Subgroup.mem_map_of_mem ρk (show g ∈ H from hg.1)))
  refine Subgroup.mem_map.mpr ⟨j, ⟨hj, ?_⟩, heq⟩
  have hdiff : j * g⁻¹ ∈ ρk.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, heq, mul_inv_cancel]
  have hjker := ρa.ker.mul_mem (hker hdiff) hg.2
  rw [mul_assoc, inv_mul_cancel, mul_one] at hjker
  exact hjker

/-- Equality at level k is preserved after imposing the level a congruence. -/
theorem map_inf_ker_eq (H J : Subgroup G) (ρa : G →* A) (ρk : G →* K)
    (hker : ρk.ker ≤ ρa.ker) (hmap : H.map ρk = J.map ρk) :
    (H ⊓ ρa.ker).map ρk = (J ⊓ ρa.ker).map ρk :=
  le_antisymm (map_inf_ker_le H J ρa ρk hker hmap.le)
    (map_inf_ker_le J H ρa ρk hker hmap.ge)

/-- The lattice is given by a preimage under reduction. Its stability depends only
on the reduced image of the congruence subgroup. -/
theorem stable_preimage_of_map_eq {V W : Type*} [SMul G V] [SMul K W]
    (H J : Subgroup G) (ρa : G →* A) (ρk : G →* K)
    (hker : ρk.ker ≤ ρa.ker) (hmap : H.map ρk = J.map ρk)
    (π : V → W) (S : Set W) (hequiv : ∀ g x, π (g • x) = ρk g • π x)
    (hstable : ∀ g ∈ H ⊓ ρa.ker, Set.MapsTo (g • ·) (π ⁻¹' S) (π ⁻¹' S)) :
    ∀ g ∈ J ⊓ ρa.ker, Set.MapsTo (g • ·) (π ⁻¹' S) (π ⁻¹' S) := by
  intro g hg x hx
  have hmem : ρk g ∈ (H ⊓ ρa.ker).map ρk := by
    rw [map_inf_ker_eq H J ρa ρk hker hmap]
    exact Subgroup.mem_map_of_mem ρk hg
  obtain ⟨j, hj, heq⟩ := Subgroup.mem_map.mp hmem
  change π (g • x) ∈ S
  rw [hequiv, ← heq, ← hequiv]
  exact hstable j hj hx

/-- The relative index equals the cardinality of the coarse image. -/
theorem relIndex_inf_ker_eq_card_map (H : Subgroup G) (ρa : G →* A) :
    (H ⊓ ρa.ker).relIndex H = Nat.card (H.map ρa) := by
  rw [Subgroup.inf_relIndex_left, Subgroup.relIndex_ker]

/-- The bound uses the fixed target at level a, independently of level k. -/
theorem relIndex_inf_ker_le_card (H : Subgroup G) (ρa : G →* A) [Finite A] :
    (H ⊓ ρa.ker).relIndex H ≤ Nat.card A := by
  rw [relIndex_inf_ker_eq_card_map]
  exact Nat.card_le_card_of_injective (H.map ρa).subtype (H.map ρa).subtype_injective

end Q473.Limit
