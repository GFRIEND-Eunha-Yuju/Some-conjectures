import PositiveRETQuotientArrow
import PositiveRETFrameModels
open AlgebraicGeometry CategoryTheory Topology
namespace Positive
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

theorem ret_frame_action {R N V P : SchFT ℂ} {s t : R ⟶ N}
    {E G Q I : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {a : G → E → E} {L : R.ratPt → E → E} {H : Subgroup G}
    {U : I → Set N.ratPt} {u : ∀ i, U i → E}
    (C : RetFrameCoord U u s.pt t.pt a L H)
    (hinj : ∀ x, Function.Injective (fun g => a g x))
    (hm : ∀ g h x, a (g*h) x = a g (a h x))
    (heq : ∀ r g i (hi : s.pt r ∈ U i),
      L r (a g (u i ⟨s.pt r,hi⟩)) = a g (L r (u i ⟨s.pt r,hi⟩)))
    (har : ∀ i j, ContinuousOn (C.ar i j) (s.pt ⁻¹' U i ∩ t.pt ⁻¹' U j))
    [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] (φ : H →* Q)
    (Z : FiberBundleCore I N.ratPt Q) (hZ : Z.baseSet = U)
    (htr : ∀ i j x v, Z.coordChange i j x v = φ (C.tr i j x) * v)
    (q : V ⟶ N) [Etale q.hom] [IsSeparated q.hom] (e : Z.TotalSpace ≃ₜ V.ratPt)
    (he : ∀ z, q.pt (e z) = Z.proj z)
    (r : P ⟶ R) (l : P ⟶ V) (hl : l ≫ q = r ≫ s) :
    ∃ b : P ⟶ V, b ≫ q = r ≫ t ∧ ∀ x : P.ratPt,
      b.pt x = e (retBundleArrow Z s.pt t.pt (fun i j y => φ (C.ar i j y))
        (r.pt x) (e.symm (l.pt x))) := by
  subst U
  refine ret_quotient_arrow s t Z (fun i j y => φ (C.tr i j y)) htr
    (fun i j y => φ (C.ar i j y)) ?_ ?_ q e he r l hl
  · exact fun i j => (show Continuous φ from continuous_of_discreteTopology).comp_continuousOn (har i j)
  · intro i j i' j' y hi hj hi' hj'
    rw [← map_mul,← map_mul,C.ar_change hinj hm heq i j i' j' y hi hj hi' hj']

#print axioms ret_frame_action
end Positive
