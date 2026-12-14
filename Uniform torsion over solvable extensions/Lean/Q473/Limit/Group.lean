import Mathlib

namespace Q473.Limit

variable {G : Type*} [Group G] {K : ℕ → Type*} [∀ k, Group (K k)]

/-- In a compact group, nested closed congruence kernels separating the identity
are cofinal among its open neighbourhoods. -/
theorem exists_pos_ker_subset [TopologicalSpace G] [CompactSpace G]
    (ρ : ∀ k, G →* K k) (hanti : Antitone fun k => (ρ k).ker)
    (hclosed : ∀ k, IsClosed ((ρ k).ker : Set G))
    (hsep : ∀ x : G, (∀ k, ρ k x = 1) → x = 1)
    (U : Set G) (hU : IsOpen U) (h1 : (1 : G) ∈ U) :
    ∃ k : ℕ, 0 < k ∧ ((ρ k).ker : Set G) ⊆ U := by
  by_contra h
  let C : ℕ → Set G := fun k => ((ρ k).ker : Set G) ∩ Uᶜ
  have hc : ∀ k, IsClosed (C k) := fun k => (hclosed k).inter hU.isClosed_compl
  have hne : ∀ k, (C k).Nonempty := by
    intro k
    have hsub : ¬ ((ρ (k+1)).ker : Set G) ⊆ U :=
      fun hs => h ⟨k+1, Nat.succ_pos k, hs⟩
    obtain ⟨x, hx, hxu⟩ := Set.not_subset.mp hsub
    exact ⟨x, hanti (Nat.le_succ k) hx, hxu⟩
  have hmono : ∀ k, C (k+1) ⊆ C k :=
    fun k _ hx => ⟨hanti (Nat.le_succ k) hx.1, hx.2⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hmono hne (hc 0).isCompact hc
  have he : x = 1 := hsep x fun k => (Set.mem_iInter.mp hx k).1
  exact (Set.mem_iInter.mp hx 0).2 (he.symm ▸ h1)

theorem exists_pos_ker_le_of_closed_finiteIndex [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] (ρ : ∀ k, G →* K k)
    (hanti : Antitone fun k => (ρ k).ker)
    (hclosed : ∀ k, IsClosed ((ρ k).ker : Set G))
    (hsep : ∀ x : G, (∀ k, ρ k x = 1) → x = 1)
    (H : Subgroup G) [H.FiniteIndex] (hH : IsClosed (H : Set G)) :
    ∃ k : ℕ, 0 < k ∧ (ρ k).ker ≤ H :=
  exists_pos_ker_subset ρ hanti hclosed hsep H
    (H.isOpen_of_isClosed_of_finiteIndex hH) H.one_mem

end Q473.Limit
