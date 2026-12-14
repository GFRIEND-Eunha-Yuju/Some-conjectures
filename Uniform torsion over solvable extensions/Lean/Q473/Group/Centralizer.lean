import Mathlib

/-!
The self-centralizing subgroup in the scalar case of the solvable linear group bound.
The descent uses intersections with the derived series in the ambient group.
-/

namespace Q473.GroupTheory

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- Maximality among normal subgroups with central commutators forces the centralizer
to be the center if every abelian normal subgroup is central. -/
theorem centralizer_eq_center_of_maximal [hsolvable : Group.IsSolvable G]
    (hcentral : ∀ H : Subgroup G, H.Normal → IsMulCommutative H → H ≤ center G)
    {N : Subgroup G}
    (hmax : Maximal (fun H : Subgroup G =>
      H.Normal ∧ center G ≤ H ∧ ⁅H, H⁆ ≤ center G) N) :
    centralizer (N : Set G) = center G := by
  haveI : N.Normal := hmax.1.1
  have step (H : Subgroup G) [H.Normal] (hHN : H ≤ centralizer (N : Set G))
      (hcomm : ⁅H, H⁆ ≤ center G) : H ≤ center G := by
    have hcross : ⁅H, N⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr hHN
    have hjoin : ⁅N ⊔ H, N ⊔ H⁆ ≤ center G := by
      rw [commutator_sup_right, commutator_sup_left, commutator_sup_left,
        Subgroup.commutator_comm N H, hcross]
      exact sup_le (sup_le hmax.1.2.2 bot_le) (sup_le bot_le hcomm)
    have hle : N ⊔ H ≤ N :=
      hmax.2 ⟨inferInstance, hmax.1.2.1.trans le_sup_left, hjoin⟩ le_sup_left
    apply hcentral H inferInstance
    apply commutator_self_eq_bot_iff.mp
    exact le_bot_iff.mp ((commutator_mono_right (le_sup_right.trans hle)).trans hcross.le)
  have descend (n : ℕ) :
      centralizer (N : Set G) ⊓ Subgroup.derivedSeries G n ≤ center G →
      centralizer (N : Set G) ≤ center G := by
    induction n with
    | zero =>
      intro h
      simpa using h
    | succ n ih =>
      intro h
      apply ih
      apply step _ inf_le_left
      rw [Subgroup.derivedSeries_succ] at h
      exact (le_inf (commutator_le_of_le inf_le_left inf_le_left)
        (commutator_mono inf_le_right inf_le_right)).trans h
  obtain ⟨⟨n, hn⟩⟩ := hsolvable
  refine le_antisymm (descend n ?_) (center_le_centralizer _)
  simp [hn]

/-- The finite solvable scalar case supplies a normal subgroup whose commutator
subgroup lies in the center and whose centralizer is precisely the center. -/
theorem exists_normal_centralizer_eq_center [Finite G] [Group.IsSolvable G]
    (hcentral : ∀ H : Subgroup G, H.Normal → IsMulCommutative H → H ≤ center G) :
    ∃ N : Subgroup G, N.Normal ∧ center G ≤ N ∧ ⁅N, N⁆ ≤ center G ∧
      centralizer (N : Set G) = center G := by
  have hfinite : {H : Subgroup G | H.Normal ∧ center G ≤ H ∧ ⁅H, H⁆ ≤ center G}.Finite :=
    Set.toFinite _
  obtain ⟨N, hmax⟩ := hfinite.exists_maximal
    ⟨center G, inferInstance, le_rfl, (commutator_center_left (center G)).le.trans bot_le⟩
  exact ⟨N, hmax.1.1, hmax.1.2.1, hmax.1.2.2, centralizer_eq_center_of_maximal hcentral hmax⟩

end Q473.GroupTheory
