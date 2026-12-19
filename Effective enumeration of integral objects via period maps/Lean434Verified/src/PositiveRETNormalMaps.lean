import PositiveRETNormalId

open AlgebraicGeometry CategoryTheory Topology Filter
open OAI.NumberTheory.Transcendence.Analytic

namespace Positive
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

def LocallyHolSeparated (Z : Type*) [TopologicalSpace Z] [Plots Z] : Prop :=
  ∀ z : Z, ∃ V ∈ 𝓝 z, ∀ a ∈ V, ∀ b ∈ V,
    (∀ p : Z → ℂ, (∀ t ∈ V, HolAt p t) → p a = p b) → a = b

theorem ret_normal_maps (X : SchFT ℂ) [IsQuasiProjective X.π] [IrreducibleSpace X.X]
    (hn : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x))
    {Z : Type*} [TopologicalSpace Z] [Plots Z] [T2Space Z] (hz : LocallyHolSeparated Z)
    {U : Set X.ratPt} (ho : IsOpen U) (hc : IsConnected U)
    {f g : X.ratPt → Z} (hf : ∀ x ∈ U, HolAt f x) (hg : ∀ x ∈ U, HolAt g x)
    {x : X.ratPt} (hx : x ∈ U) (he : f =ᶠ[𝓝 x] g) : Set.EqOn f g U := by
  have := ret_normal_locallyPathConnected X hn
  let S := {y : X.ratPt | f =ᶠ[𝓝 y] g}
  have hs : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact (show ∀ᶠ z in 𝓝 y, f z = g z from hy).eventually_nhds
  suffices h : U ⊆ S from fun y hy => (show f =ᶠ[𝓝 y] g from h hy).eq_of_nhds
  refine hc.isPreconnected.subset_of_closure_inter_subset hs ⟨x, hx, he⟩ ?_
  rintro y ⟨hy, hyU⟩
  have cy := (hf y hyU).continuousAt
  have dy := (hg y hyU).continuousAt
  have ey : f y = g y := tendsto_nhds_unique_of_frequently_eq cy dy
    ((mem_closure_iff_frequently.mp hy).mono fun z h =>
      (show f =ᶠ[𝓝 z] g from h).eq_of_nhds)
  obtain ⟨V, hv, sep⟩ := hz (f y)
  have hn' : U ∩ (f ⁻¹' V ∩ g ⁻¹' V) ∈ 𝓝 y :=
    inter_mem (ho.mem_nhds hyU) (inter_mem (cy.preimage_mem_nhds hv)
      (dy.preimage_mem_nhds (ey ▸ hv)))
  obtain ⟨W, ⟨hw, hyw, hwc⟩, hsub⟩ := (LocallyConnectedSpace.open_connected_basis y).mem_iff.mp hn'
  obtain ⟨a, ha, haS⟩ := mem_closure_iff_nhds.mp hy W (hw.mem_nhds hyw)
  have ea : f =ᶠ[𝓝 a] g := haS
  change ∀ᶠ b in 𝓝 y, f b = g b
  filter_upwards [hw.eventually_mem hyw] with b hb
  apply sep (f b) (hsub hb).2.1 (g b) (hsub hb).2.2
  intro p hp
  exact ret_normal_id X hn hw hwc (f := p ∘ f) (g := p ∘ g)
    (fun z h => (hp _ (hsub h).2.1).comp (hf z (hsub h).1))
    (fun z h => (hp _ (hsub h).2.2).comp (hg z (hsub h).1))
    ha (ea.fun_comp p) hb

#print axioms ret_normal_maps
end Positive
