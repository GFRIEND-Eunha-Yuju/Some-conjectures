import Q473.Group.Centralizer

/-! Centralizers in arbitrary solvable groups with central abelian normal subgroups. -/

namespace Q473.GroupTheory

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- A maximal normal subgroup containing the center and having central commutators
exists even when the ambient group is infinite. -/
theorem exists_maximal_normal_central_commutators (G : Type*) [Group G] :
    ∃ N : Subgroup G, center G ≤ N ∧
      Maximal (fun H : Subgroup G => H.Normal ∧ center G ≤ H ∧ ⁅H, H⁆ ≤ center G) N := by
  refine zorn_le_nonempty₀
    {H : Subgroup G | H.Normal ∧ center G ≤ H ∧ ⁅H, H⁆ ≤ center G} ?_ (center G)
    ⟨inferInstance, le_rfl, (commutator_center_left (center G)).le.trans bot_le⟩
  intro c hc hchain H hH
  refine ⟨sSup c, ⟨sSup_normal c (fun _ h => (hc h).1),
    (hc hH).2.1.trans (le_sSup hH), ?_⟩, fun _ h => le_sSup h⟩
  apply commutator_le.mpr
  intro x hx y hy
  obtain ⟨X, hX, hxX⟩ := (mem_sSup_of_directedOn ⟨H, hH⟩ hchain.directedOn).mp hx
  obtain ⟨Y, hY, hyY⟩ := (mem_sSup_of_directedOn ⟨H, hH⟩ hchain.directedOn).mp hy
  obtain ⟨M, hM, hXM, hYM⟩ := hchain.directedOn X hX Y hY
  exact (hc hM).2.2 (commutator_mem_commutator (hXM hxX) (hYM hyY))

/-- The self-centralizing subgroup argument uses solvability but no cardinality bound. -/
theorem exists_normal_centralizer_eq_center_of_solvable [Group.IsSolvable G]
    (hcentral : ∀ H : Subgroup G, H.Normal → IsMulCommutative H → H ≤ center G) :
    ∃ N : Subgroup G, N.Normal ∧ center G ≤ N ∧ ⁅N, N⁆ ≤ center G ∧
      centralizer (N : Set G) = center G := by
  obtain ⟨N, hcenter, hmax⟩ := exists_maximal_normal_central_commutators G
  exact ⟨N, hmax.1.1, hcenter, hmax.1.2.2, centralizer_eq_center_of_maximal hcentral hmax⟩

end Q473.GroupTheory
