import PositiveImmersion
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart

open Filter Topology OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
namespace Positive

set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model V} {F : E → Flag M} {a : E}

theorem flag_immersion
    (hh : ∀ᶠ x in 𝓝 a, Horizontal (fun z => (F z).fil) x)
    (hi : ∀ᶠ x in 𝓝 a, ∀ᶠ y in 𝓝 x, F y = F x → y = x) :
    ∃ᶠ x in 𝓝 a, invisible (fun z => (F z).fil) x = ⊥ := by
  intro hn
  have hm : ∀ᶠ x in 𝓝 a, F x ∈ (F a).hood :=
    (Horizontal.continuousAt (F := F) hh.self_of_nhds).eventually (F a).hood_mem_nhds
  obtain ⟨s,hs,ho,ha⟩ := mem_nhds_iff.mp (hh.and (hi.and (hm.and hn)))
  obtain ⟨x,hx,hd⟩ := immersion_exists (f := fun z => (F a).chart (F z)) ho ⟨a,ha⟩
    (fun _ hz => ((hs hz).1.analyticAt_chart (hs hz).2.2.1).contDiffAt) (by
      intro z hz
      filter_upwards [ho.eventually_mem hz,(hs hz).2.1] with y hy he
      exact fun e => he ((F a).chart_injOn (hs hy).2.2.1 (hs hz).2.2.1 e))
  apply (hs hx).2.2.2
  apply bot_unique
  intro v hv
  change v = 0
  apply hd
  rw [map_zero]
  exact ((hs hx).1.invisible_iff (hs hx).2.2.1 v).mp hv

end Positive
