import PositiveRETFrameFinite
import PositiveRETFrameContinuous

open AlgebraicGeometry CategoryTheory Topology
open OAI.NumberTheory.Transcendence.Geo
namespace Positive
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem ret_frame_fg {R X : SchFT ℂ} (s t : R ⟶ X)
    {E G : Type} [TopologicalSpace E] [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (f : E → X.ratPt) (h : IsCoveringMap f) (hf : Function.Surjective f)
    (a : G → E → E) (ha : ∀ g, Continuous (a g)) (hover : ∀ g x, f (a g x) = f x)
    (hinj : ∀ x, Function.Injective (fun g => a g x))
    (htrans : ∀ x y, f x = f y → ∃ g, a g x = y)
    (L : R.ratPt → E → E) (hL : ∀ r x, f x = s.pt r → f (L r x) = t.pt r)
    (hc : ∀ {Y : Type} [TopologicalSpace Y] (r : Y → R.ratPt) (x : Y → E),
      Continuous r → Continuous x → (∀ y, f (x y) = s.pt (r y)) →
      Continuous (fun y => L (r y) (x y)))
    (h1 : ∀ x, a 1 x = x) (hm : ∀ g h x, a (g * h) x = a g (a h x))
    (e : X.ratPt → R.ratPt) (es : ∀ x, s.pt (e x) = x) (et : ∀ x, t.pt (e x) = x)
    (el : ∀ x y, f y = x → L (e x) y = y) :
    ∃ (n : ℕ) (U : Fin n → Set X.ratPt) (u : ∀ i, U i → E) (H : Subgroup G)
      (C : RetFrameCoord U u s.pt t.pt a L H),
      SA.GoodCover Set.univ U ∧ (∀ i, Continuous (u i)) ∧ (∀ i x, f (u i x) = x.val) ∧
      Group.FG H ∧ (∀ i j, ContinuousOn (C.tr i j) (U i ∩ U j)) ∧
      (∀ i j, ContinuousOn (C.ar i j) (s.pt ⁻¹' U i ∩ t.pt ⁻¹' U j)) := by
  classical
  obtain ⟨n,U,u,S,hU,hu,he,hfin,hS⟩ :=
    ret_frame_finite s t f h hf a ha hover hinj htrans L hL hc
  obtain ⟨C⟩ := ret_frame_coord U u s.pt t.pt a L S h1 hm hS e es et
    (fun i x hi => el x (u i ⟨x,hi⟩) (he i _))
  refine ⟨n,U,u,Subgroup.closure S,C,hU,hu,he,?_,?_,?_⟩
  · apply (Group.fg_iff_subgroup_fg _).mpr
    exact ⟨hfin.toFinset,by rw [Set.Finite.coe_toFinset]⟩
  · exact C.tr_continuous hinj f h hu ha hover
  · exact C.ar_continuous hinj f h hu ha hover
      (s.hom.continuous_an s.over) (t.hom.continuous_an t.over) hc he

theorem ret_frame_map_continuous {I X R G Q : Type} [TopologicalSpace X]
    [TopologicalSpace R] [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Group Q] [TopologicalSpace Q] {H : Subgroup G} (φ : H →* Q)
    {U : I → Set X} {s t : R → X} {tr : I → I → X → H} {ar : I → I → R → H}
    (ht : ∀ i j, ContinuousOn (tr i j) (U i ∩ U j))
    (ha : ∀ i j, ContinuousOn (ar i j) (s ⁻¹' U i ∩ t ⁻¹' U j)) :
    (∀ i j, ContinuousOn (fun x => φ (tr i j x)) (U i ∩ U j)) ∧
    (∀ i j, ContinuousOn (fun r => φ (ar i j r)) (s ⁻¹' U i ∩ t ⁻¹' U j)) := by
  have hφ : Continuous φ := continuous_of_discreteTopology
  exact ⟨fun i j => hφ.comp_continuousOn (ht i j),
    fun i j => hφ.comp_continuousOn (ha i j)⟩

#print axioms ret_frame_fg
#print axioms ret_frame_map_continuous
end Positive
