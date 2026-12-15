import PositiveImmersion
import OAI.NumberTheory.Transcendence.Geo.An.IFT

open Filter Topology Function OAI.NumberTheory.Transcendence.Analytic

namespace Positive
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type*} [TopologicalSpace X] [Plots X] [CManifold X]
    [TopologicalSpace Y] [Plots Y] [CManifold Y] {f : X → Y}

theorem holImmersionAt_exists_in {s : Set X} (ho : IsOpen s) (hn : s.Nonempty)
    (hf : ∀ x ∈ s, HolAt f x)
    (hi : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, f y = f x → y = x) :
    ∃ x ∈ s, HolImmersionAt f x := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨e, he⟩ := hasDim_cdim x
  obtain ⟨g, hg⟩ := hasDim_cdim (f x)
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ s ∧ f z ∈ g.source :=
    (ho.eventually_mem hx).and
      ((hf x hx).continuousAt.tendsto.eventually (g.open_source.eventually_mem hg))
  have htarget : ∀ᶠ t in 𝓝 (e x),
      t ∈ e.target ∧ e.symm t ∈ s ∧ f (e.symm t) ∈ g.source := by
    apply (e.open_target.eventually_mem (e.map_source he)).and
    have ht := (e.symm_regAt (e.map_source he)).continuousAt.tendsto
    rw [e.left_inv he] at ht
    exact ht.eventually hnear
  obtain ⟨u, hu, ou, xu⟩ := mem_nhds_iff.mp htarget
  let p := g ∘ (f ∘ e.symm)
  have hp : ∀ t ∈ u, HolAt p t := by
    intro t ht
    obtain ⟨ht', hs, hg'⟩ := hu ht
    exact (g.regAt hg').comp (f := f ∘ e.symm) (x := t)
      ((hf _ hs).comp (e.symm_regAt ht'))
  have hip : ∀ t ∈ u, ∀ᶠ v in 𝓝 t, p v = p t → v = t := by
    intro t ht
    obtain ⟨ht', hs, hg'⟩ := hu ht
    filter_upwards [ou.eventually_mem ht,
      (e.symm_regAt ht').continuousAt.tendsto.eventually (hi _ hs)] with v hv hv'
    intro h
    have eq : f (e.symm v) = f (e.symm t) :=
      (g.left_inv (hu hv).2.2).symm.trans ((congrArg g.symm h).trans (g.left_inv hg'))
    exact (e.right_inv (hu hv).1).symm.trans
      ((congrArg e (hv' eq)).trans (e.right_inv ht'))
  obtain ⟨t, ht, hd⟩ := immersion_exists (f := p) ou ⟨_, xu⟩
    (fun t ht => (hp t ht).analyticAt.contDiffAt) hip
  obtain ⟨ht', hs, hg'⟩ := hu ht
  refine ⟨e.symm t, hs, (e.symm.holIsoAt ht').holImmersionAt_comp_iff.mp ?_⟩
  exact HolImmersionAt.of_comp (g := ⇑g) (g.regAt hg')
    ((hf _ hs).comp (e.symm_regAt ht')) (.of_fderiv_injective (hp t ht) hd)

theorem holImmersionAt_exists [Nonempty X] (hf : ∀ x, HolAt f x)
    (hi : ∀ x, ∀ᶠ y in 𝓝 x, f y = f x → y = x) :
    ∃ x, HolImmersionAt f x := by
  obtain ⟨x, _, h⟩ := holImmersionAt_exists_in (f := f) isOpen_univ
    Set.univ_nonempty (fun t _ => hf t) (fun t _ => hi t)
  exact ⟨x, h⟩

end Positive
