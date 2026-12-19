import EtaleAtlas

open AlgebraicGeometry CategoryTheory
namespace Positive
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

theorem lift_open_point {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}}
    (f : X ⟶ Y) [Etale f] (y : Spec (CommRingCat.of k) ⟶ Y) (U : X.Opens)
    (h : y default ∈ f '' (U : Set X)) :
    ∃ x : Spec (CommRingCat.of k) ⟶ X, x ≫ f = y ∧ x default ∈ U := by
  have hp : y (IsLocalRing.closedPoint k) ∈ Set.range (U.ι ≫ f) := by
    obtain ⟨x, hx, he⟩ := h
    have hx' : x ∈ Set.range U.ι := by rw [Scheme.Opens.range_ι]; exact hx
    obtain ⟨t, rfl⟩ := hx'
    refine ⟨t, ?_⟩
    rw [Scheme.Hom.comp_apply, he]
    exact congrArg y (Subsingleton.elim _ _)
  obtain ⟨z, hz⟩ := Q478.External.etale_atlas_lift (D := k) (K := k) (U.ι ≫ f) y hp
  refine ⟨z ≫ U.ι, (Category.assoc _ _ _).trans hz, ?_⟩
  have hm : (z ≫ U.ι) default ∈ Set.range U.ι := ⟨z default, rfl⟩
  rwa [Scheme.Opens.range_ι] at hm

#print axioms lift_open_point
end Positive
