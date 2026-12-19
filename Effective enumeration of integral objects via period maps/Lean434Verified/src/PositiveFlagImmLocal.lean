import PositiveImmHol

open Filter Topology OAI.NumberTheory.Transcendence.Analytic

namespace Positive

variable {X Y D : Type*} [TopologicalSpace X] [Plots X] [CManifold X]
    [TopologicalSpace Y] [Plots Y] [CManifold Y]

theorem flag_imm_local {p : X → D} {c : X → Y} {a : X}
    (hc : ∀ᶠ x in 𝓝 a, HolAt c x)
    (he : ∀ᶠ x in 𝓝 a, ∀ᶠ y in 𝓝 x, c y = c x → p y = p x)
    (hi : ∀ᶠ x in 𝓝 a, ∀ᶠ y in 𝓝 x, p y = p x → y = x) :
    ∃ᶠ x in 𝓝 a, HolImmersionAt c x := by
  intro h
  obtain ⟨s,hs,ho,ha⟩ := mem_nhds_iff.mp (hc.and (he.and (hi.and h)))
  obtain ⟨x,hx,hc'⟩ := holImmersionAt_exists_in (f := c) ho ⟨a,ha⟩
    (fun _ hx => (hs hx).1) (by
      intro x hx
      obtain ⟨_,h₁,h₂,_⟩ := hs hx
      filter_upwards [h₁,h₂] with y hy hy' using fun e => hy' (hy e))
  exact (hs hx).2.2.2 hc'

end Positive
