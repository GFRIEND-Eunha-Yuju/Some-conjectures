import PositiveMixedSection
import PositiveCornerPartial
open OAI.NumberTheory.Transcendence.MumfordTate.Spec
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Filter Topology
namespace Positive
set_option maxHeartbeats 3500000
variable {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

theorem mixed_fill {J : Set r} {E : Type} [TopologicalSpace E] {p : E → MixedBase J}
    (hp : IsCoveringMap p) (a : MixedTube J) (e : E) (he : p e = mixedQ J a)
    (γ : ∀ i : J, Path a (mixedTranslate i a))
    (hclosed : ∀ i, hp.liftPath ((γ i).map (mixedQ J).continuous).toContinuousMap e
      (((γ i).map (mixedQ J).continuous).source.trans he.symm) 1 = e)
    (B : Pairing n) (F : E → Filtration n)
    (hl : ∀ v : E, ∃ f : (r → ℂ) → Filtration n,
      B.Positive (f (p v).val) ∧ Horizontal f (p v).val ∧
      ∀ᶠ w in 𝓝 v, F w = f (p w).val) :
    ∃ (s : C(MixedBase J,E)) (G : (r → ℂ) → Filtration n),
      s (mixedQ J a) = e ∧ (∀ x, p (s x) = x) ∧
      ∀ᶠ q in 𝓝 (0 : r → ℂ), B.Positive (G q) ∧ Horizontal G q ∧
        ∀ hq : ‖q‖ < 1 ∧ ∀ i ∈ J, q i ≠ 0, F (s ⟨q,hq⟩) = G q := by
  classical
  obtain ⟨s,hs,ps⟩ := mixed_section hp a e he γ hclosed
  let U := {q : r → ℂ | ‖q‖ < 1 ∧ ∀ i ∈ J, q i ≠ 0}
  have ho : IsOpen U := by
    have hn : IsOpen {q : r → ℂ | ∀ i ∈ J, q i ≠ 0} := by
      rw [show {q : r → ℂ | ∀ i ∈ J, q i ≠ 0} = ⋂ i : J, {q : r → ℂ | q i.val ≠ 0}
        by ext; simp]
      exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i.val) continuous_const
    exact (isOpen_lt continuous_norm continuous_const).inter hn
  let f (q : r → ℂ) := if hq : q ∈ U then F (s ⟨q,hq⟩) else F e
  have hf (q : r → ℂ) (hq : q ∈ U) : B.Positive (f q) ∧ Horizontal f q := by
    let x : MixedBase J := ⟨q,hq⟩
    obtain ⟨g,hg,hh,hv⟩ := hl (s x)
    rw [ps] at hg hh
    have hloc : ∀ᶠ y in 𝓝 x, F (s y) = g y.val := by
      filter_upwards [s.continuous.continuousAt.eventually hv] with y hy
      simpa only [ps] using hy
    have eq : g =ᶠ[𝓝 q] f := by
      change ∀ᶠ y in 𝓝 x.val, g y = f y
      rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq x]

      exact Filter.eventually_map.mpr (hloc.mono fun y hy => by simpa [f,y.property] using hy.symm)
    exact ⟨by rw [← eq.eq_of_nhds]; exact hg,hh.congr eq⟩
  obtain ⟨G,hG⟩ := corner_partial B f J (fun q hq hn => hf q ⟨hq,hn⟩)
  refine ⟨s,G,hs,ps,?_⟩
  filter_upwards [hG] with q hq
  refine ⟨hq.1,hq.2.1,fun h => ?_⟩
  simpa [f,show q ∈ U from h] using hq.2.2 h.2

#print axioms mixed_fill
end Positive


