import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import Mathlib.AlgebraicGeometry.PullbackCarrier

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Positive
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem open_lift {K : Type} [Field K] [IsAlgClosed K] {X Z : Scheme.{0}}
    (f : X ⟶ Z) [LocallyOfFiniteType f] (y : Z.pt K) (W : X.Opens)
    (hy : y.support ∈ f '' (W : Set X)) :
    ∃ z : X.pt K, f.pt z = y ∧ z.support ∈ W := by
  obtain ⟨x,hx,he⟩ := hy
  have hm : x ∈ Set.range (pullback.fst f y.hom) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨_,he.symm⟩
  obtain ⟨p,rfl⟩ := hm
  obtain ⟨⟨u,hu⟩,hw⟩ := (pullback.snd f y.hom).exists_geom_of_locallyClosed
    (Sp.pt (RingHom.id K)) ⟨p,hx⟩
    (W.isOpen.isLocallyClosed.preimage (pullback.fst f y.hom).continuous)
  refine ⟨(pullback.fst f y.hom).pt u, ?_, hw⟩
  rw [← Scheme.pt.pt_comp, pullback.condition, Scheme.pt.pt_comp, hu]
  exact y.pt_hom_id

#print axioms open_lift
end Positive

