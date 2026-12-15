import PositiveCornerTube
import PositiveFlagPlots
open Filter Topology
open OAI.NumberTheory.Transcendence.MumfordTate.Spec
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
namespace Positive
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5500
set_option backward.isDefEq.respectTransparency false
variable {n E : Type} [DecidableEq n] [Fintype n] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Pairing n} {F G : E → Filtration n} {x : E}

theorem corner_agree {S : Set E} (hs : Dense S)
    (hf : ∀ᶠ y in 𝓝 x, B.Positive (F y) ∧ Horizontal F y)
    (hg : ∀ᶠ y in 𝓝 x, B.Positive (G y) ∧ Horizontal G y)
    (he : ∀ᶠ y in 𝓝 x, y ∈ S → F y = G y) : F =ᶠ[𝓝 x] G := by
  classical
  let f : E → Flag B.model := fun y => if h : B.Positive (F y) then h.flag else hf.self_of_nhds.1.flag
  let g : E → Flag B.model := fun y => if h : B.Positive (G y) then h.flag else hg.self_of_nhds.1.flag
  have ef : F =ᶠ[𝓝 x] (fun y => (f y).fil) := by
    filter_upwards [hf] with y hy
    simp only [f,dite_eq_left hy.1]
    rfl
  have eg : G =ᶠ[𝓝 x] (fun y => (g y).fil) := by
    filter_upwards [hg] with y hy
    simp only [g,dite_eq_left hy.1]
    rfl
  filter_upwards [hf,hg,ef.eventually_nhds,eg.eventually_nhds,he.eventually_nhds]
    with y hy hz a b c
  change F =ᶠ[𝓝 y] (fun z => (f z).fil) at a
  change G =ᶠ[𝓝 y] (fun z => (g z).fil) at b
  change ∀ᶠ z in 𝓝 y, z ∈ S → F z = G z at c
  have cf : ContinuousAt f y := Horizontal.continuousAt (F := f) (hy.2.congr a)
  have cg : ContinuousAt g y := Horizontal.continuousAt (F := g) (hz.2.congr b)
  have eq : f y = g y := by
    apply tendsto_nhds_unique_of_frequently_eq cf cg
    have hs' : ∃ᶠ z in 𝓝 y, z ∈ S := mem_closure_iff_frequently.mp (hs y)
    refine (hs'.and_eventually (a.and (b.and c))).mono ?_
    intro z hz'
    apply OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Flag.ext
    change (f z).fil = (g z).fil
    exact hz'.2.1.symm.trans ((hz'.2.2.2 hz'.1).trans hz'.2.2.1)
  exact a.eq_of_nhds.trans ((congrArg (fun u : Flag B.model => u.fil) eq).trans b.eq_of_nhds.symm)

#print axioms corner_agree
end Positive

