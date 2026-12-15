import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VExtension
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDisc

open OAI.NumberTheory.Transcendence.MumfordTate
open Spec H.VHS Matrix Filter Topology
open scoped Matrix.Norms.Operator

namespace Positive
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 5500
noncomputable section

variable {n E : Type} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : E → Filtration n} {x : E} {R : E → ℤ → Mat n}

theorem corner_lift_of_lowers (ha : ∀ p, AnalyticAt ℂ (R · p) x)
    (hp : ∀ᶠ y in 𝓝 x, ProjectsFil (R y) (F y))
    {S : Set E} (hx : x ∈ closure S)
    (hl : ∀ y ∈ S, ∀ p, ∀ s, IsSection F y p s →
      ∀ a, fderiv ℂ s y a ∈ F y (p - 1))
    (p : ℤ) (v : n → ℂ) (hv : v ∈ F x p) :
    ∃ s, IsSection F x p s ∧ s x = v ∧ ∀ a, fderiv ℂ s x a ∈ F x (p - 1) := by
  let s : E → (n → ℂ) := fun y => R y p *ᵥ v
  have hol : AnalyticAt ℂ s x := ((Pairing.mvEval v).analyticAt _).comp (ha p)
  have sec : IsSection F x p s := ⟨hol, hp.mono fun _ h => (h p).mem v⟩
  refine ⟨s, sec, (hp.self_of_nhds p).fix v hv, ?_⟩
  intro a
  have : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hd : Tendsto (fun y => fderiv ℂ s y a) (𝓝[S] x) (𝓝 (fderiv ℂ s x a)) :=
    (hol.fderiv.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hm : Tendsto (fun y => R y (p - 1) *ᵥ fderiv ℂ s y a) (𝓝[S] x)
      (𝓝 (R x (p - 1) *ᵥ fderiv ℂ s x a)) :=
    ((continuous_fst.matrix_mulVec continuous_snd).tendsto
      (R x (p - 1), fderiv ℂ s x a)).comp
        (((ha (p - 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hd)
  apply (hp.self_of_nhds (p - 1)).mem_iff.mpr
  apply tendsto_nhds_unique hm
  apply hd.congr'
  filter_upwards [self_mem_nhdsWithin, hp.filter_mono nhdsWithin_le_nhds,
    hol.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (eventually_eventually_nhds.mpr sec.mem).filter_mono nhdsWithin_le_nhds] with y hy hpy hsy hmem
  exact ((hpy (p - 1)).fix _ (hl y hy p s ⟨hsy, hmem⟩ a)).symm

theorem corner_lift {B : Pairing n} (ha : ∀ p, AnalyticAt ℂ (R · p) x)
    (hp : ∀ᶠ y in 𝓝 x, ProjectsFil (R y) (F y))
    {S : Set E} (hs : IsOpen S) (hx : x ∈ closure S)
    (hpos : ∀ y ∈ S, B.Positive (F y)) (hh : ∀ y ∈ S, Horizontal F y)
    (p : ℤ) (v : n → ℂ) (hv : v ∈ F x p) :
    ∃ s, IsSection F x p s ∧ s x = v ∧ ∀ a, fderiv ℂ s x a ∈ F x (p - 1) :=
  corner_lift_of_lowers ha hp hx
    (fun _ hy _ _ hsec a => Pairing.section_lowers hs hy hpos hh hsec a) p v hv

end
end Positive

#print axioms Positive.corner_lift

