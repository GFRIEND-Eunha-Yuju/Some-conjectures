import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Maps.Basic

namespace Positive

theorem ret_connected_preimage {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (hf : IsClosedMap f) (hc : ∀ b, IsConnected (f ⁻¹' {b}))
    {U : Set B} (hu : IsConnected U) : IsConnected (f ⁻¹' U) := by
  have surj : Function.Surjective f := fun b => (hc b).1
  refine ⟨?_, isPreconnected_iff_subset_of_disjoint_closed.mpr ?_⟩
  · obtain ⟨b, hb⟩ := hu.1
    obtain ⟨a, rfl⟩ := surj b
    exact ⟨a, hb⟩
  intro s t hs ht hcov hd
  have sep : ∀ b ∈ U, b ∈ f '' s → b ∈ f '' t → False := by
    intro b hb
    rintro ⟨x, hx, hxb⟩ ⟨y, hy, hyb⟩
    have sub : f ⁻¹' {b} ⊆ f ⁻¹' U := by
      intro z hz
      change f z = b at hz
      exact show f z ∈ U from hz.symm ▸ hb
    have dis : ∀ z ∈ f ⁻¹' {b}, z ∈ s → z ∈ t → False := by
      intro z hz hzs hzt
      have h : z ∈ (f ⁻¹' U) ∩ (s ∩ t) := ⟨sub hz, hzs, hzt⟩
      rw [hd] at h
      exact h
    have hem : (f ⁻¹' {b}) ∩ (s ∩ t) = ∅ :=
      Set.eq_empty_of_forall_notMem fun z h => dis z h.1 h.2.1 h.2.2
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp (hc b).2 s t hs ht
        (sub.trans hcov) hem with h | h
    · exact dis y hyb (h hyb) hy
    · exact dis x hxb hx (h hxb)
  have cover : U ⊆ f '' s ∪ f '' t := by
    intro b hb
    obtain ⟨a, rfl⟩ := surj b
    rcases hcov (show a ∈ f ⁻¹' U from hb) with h | h
    · exact Or.inl ⟨a, h, rfl⟩
    · exact Or.inr ⟨a, h, rfl⟩
  have hem : U ∩ (f '' s ∩ f '' t) = ∅ :=
    Set.eq_empty_of_forall_notMem fun b h => sep b h.1 h.2.1 h.2.2
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hu.2 _ _ (hf s hs) (hf t ht)
      cover hem with h | h
  · left
    intro a ha
    exact (hcov ha).resolve_right fun hat => sep (f a) ha (h ha) ⟨a, hat, rfl⟩
  · right
    intro a ha
    exact (hcov ha).resolve_left fun has => sep (f a) ha ⟨a, has, rfl⟩ (h ha)

end Positive
