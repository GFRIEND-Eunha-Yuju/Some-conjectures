import Mathlib
import OAI.NumberTheory.Transcendence.Geo.An.HolDomain

open Topology Filter OAI.NumberTheory.Transcendence.Analytic

namespace Positive

theorem ret_smooth_id {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
    {U : Set Y} (ho : IsOpen U) (hc : IsConnected U) {f g : Y → ℂ}
    (hf : ∀ x ∈ U, HolAt f x) (hg : ∀ x ∈ U, HolAt g x)
    {x : Y} (hx : x ∈ U) (he : f =ᶠ[𝓝 x] g) : Set.EqOn f g U := by
  let S := {y : Y | f =ᶠ[𝓝 y] g}
  have hs : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact (show ∀ᶠ z in 𝓝 y, f z = g z from hy).eventually_nhds
  have ht : IsOpen (U \ S) := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hn : ¬ ∃ᶠ z in 𝓝 y, f =ᶠ[𝓝 z] g :=
      fun h => hy.2 ((hasDim_cdim y).eventuallyEq (hf y hy.1) (hg y hy.1) h)
    exact (ho.eventually_mem hy.1).and (not_frequently.mp hn)
  intro y hy
  suffices h : f =ᶠ[𝓝 y] g from h.eq_of_nhds
  by_contra hn
  have cover : U ⊆ S ∪ (U \ S) := fun z hz =>
    or_iff_not_imp_left.mpr fun h => ⟨hz, h⟩
  obtain ⟨z, hz⟩ := hc.isPreconnected S (U \ S) hs ht cover
    ⟨x, hx, he⟩ ⟨y, hy, hy, hn⟩
  simp only [Set.mem_inter_iff, Set.mem_diff] at hz
  exact absurd (show z ∈ S from by tauto) (by tauto)

#print axioms ret_smooth_id
end Positive
