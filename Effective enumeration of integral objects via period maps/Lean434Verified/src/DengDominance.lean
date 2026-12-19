import DengWeightPull
import GenericEtale
import OAI.NumberTheory.Transcendence.Geo.An.HolDomain

/-! # Injectivity on analytic local rings, including on exceptional fibres

A single étale point suffices when the source is irreducible and the target
smooth. The image of a neighbourhood of the point in question need not be
a neighbourhood. Instead we propagate germ equality from nearby étale points.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 5500
set_option backward.isDefEq.respectTransparency false

/-- An analytic identity at a smooth image point is detected by nearby
points at which the map is locally open. -/
theorem pull_injective_of_often_open {X T : Type*} [TopologicalSpace X] [Plots X]
    [TopologicalSpace T] [Plots T] {x : X} {f : X → T} (hf : HolAt f x)
    {n : ℕ} (hd : HasDim (f x) n)
    (ho : ∃ᶠ p in 𝓝 x, Filter.map f (𝓝 p) = 𝓝 (f p)) :
    Function.Injective (HolOs.pull f hf) := by
  intro a b he
  have h : a.rep ∘ f =ᶠ[𝓝 x] b.rep ∘ f := by
    apply (HolOs.rep_pull f hf a).symm.trans
    rw [he]; exact HolOs.rep_pull f hf b
  apply HolOs.ext_rep
  apply hd.eventuallyEq a.holAt_rep b.holAt_rep
  by_contra h'
  apply h'
  intro hn
  obtain ⟨p, hp, he', hn'⟩ := (ho.and_eventually (h.eventually_nhds.and
    (hf.continuousAt.tendsto.eventually hn))).exists
  apply hn'
  rw [← hp]; exact he'

variable {Y Z : SchFT ℂ} {μ : Z ⟶ Y}

theorem dense_local_iso [IrreducibleSpace Z.X] (he : ∃ p, μ.hom.EtaleAt p) :
    Dense {p : Z.ratPt | HolIsoAt μ.pt p} := by
  have ho := μ.hom.etaleLocus.isOpen
  have hd := Z.dense_complex_pt_open (Sp.pt (.id ℂ)) ho (ho.dense he)
  apply hd.mono
  intro p hp
  have h : μ.hom.EtaleAt p.val.support := hp
  exact h.holIsoAt_an (x := p) μ.over

/-- This applies to the algebra maps used by every sheet in Deng's construction. -/
theorem localPull_injective [IrreducibleSpace Z.X] [Smooth Y.π]
    (he : ∃ p, μ.hom.EtaleAt p) (z : Z.ratPt) : Function.Injective (localPull μ z) := by
  apply pull_injective_of_often_open (μ.regAt_pt z) (hasDim_cdim (μ.pt z))
  exact (mem_closure_iff_frequently.mp (dense_local_iso he z)).mono fun _ h => h.map_nhds_eq

#print axioms pull_injective_of_often_open
#print axioms dense_local_iso
#print axioms localPull_injective
end Positive.Active.Deng
end
