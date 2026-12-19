import TestComponent54On

/-! # The common smooth open before extension of the field of definition
The node is only assumed reduced, positive and connected relative to the action.
The isolated singularity condition concerns the ambient atlas alone. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.TheoremSix.Isolated
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Component52
variable {S Z X : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {k : Type} [Field k] {a : Z ⟶ D.U} {z : Z ⟶ Sp k} [IsSFT z]
  {A : AtlasAction D a z}

/-- Both endpoints are étale, so the isolated points form a saturated clopen. -/
theorem node_not_isolated (hc : A.SaturatedConnected) (hd : 0 < topologicalKrullDim Z)
    (x : Z) : ¬ IsOpen ({x} : Set Z) := by
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace z
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian z
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace z
  have : AlgebraicGeometry.IsNoetherian Z := {}
  let T := {y : Z | IsOpen ({y} : Set Z)}
  have ds : _root_.IsDiscrete T := isDiscrete_iff_forall_mem_exists_isOpen.mpr
    fun y hy ↦ ⟨{y},hy,inter_eq_self_of_subset_left (singleton_subset_iff.mpr hy)⟩
  have : DiscreteTopology T := isDiscrete_iff_discreteTopology.mp ds
  have : Finite T := finite_of_compact_of_discrete
  have cl : IsClopen T := by
    rw [← T.biUnion_of_singleton]
    exact ⟨T.toFinite.isClosed_biUnion fun _ h ↦
      isClosed_singleton_of_isLocallyClosed_singleton (IsOpen.isLocallyClosed h),
      isOpen_biUnion fun _ h ↦ h⟩
  let W : Z.Opens := ⟨T,cl.isOpen⟩
  have := A.source_etale
  have sat : A.Saturated W := SetLike.ext fun r ↦
    (open_point_iff A.act r).trans (open_point_iff (pullback.snd D.t a) r).symm
  intro hx
  rcases hc.2 W cl sat with hw | hw
  · have h : x ∈ W := hx
    rw [hw] at h
    exact h
  · have eq : T = univ := congrArg (fun U : Z.Opens ↦ (U : Set Z)) hw
    have : DiscreteTopology Z := isDiscrete_univ_iff.mp (eq ▸ ds)
    exact hd.not_ge (topologicalKrullDim_zero_of_discreteTopology Z)

/-- Finiteness on closed points suffices; no dominance or irreducibility. -/
theorem dense_node_preimage [JacobsonSpace X] (hc : A.SaturatedConnected) (hd : 0 < topologicalKrullDim Z)
    (i : Z ⟶ X) [IsFinite i] (V : X.Opens) (hf : (closedPoints X \ (V : Set X)).Finite) :
    Dense (i ⁻¹' (V : Set X)) := by
  have := LocallyOfFiniteType.jacobsonSpace z
  have fin := i.finite_preimage hf
  apply dense_iff_inter_open.mpr
  intro O ho hne
  by_contra hn
  have : JacobsonSpace O := JacobsonSpace.of_isOpenEmbedding ho.isOpenEmbedding_subtypeVal
  have fd : (closedPoints O).Finite := by
    rw [← ho.isOpenEmbedding_subtypeVal.preimage_closedPoints]
    apply (fin.preimage Subtype.val_injective.injOn).subset
    intro x hx
    exact ⟨i.closePoints_subset_preimage_closedPoints hx,fun h ↦ hn ⟨x.val,x.property,h⟩⟩
  have := JacobsonSpace.discreteTopology fd
  obtain ⟨x,hx⟩ := hne
  apply node_not_isolated hc hd x
  simpa only [image_singleton] using ho.isOpenMap_subtype_val _ (isOpen_discrete ({⟨x,hx⟩} : Set O))

/-- This is the actual intersection open to use in the strict transform. -/
theorem node_comparison_open [PerfectField k] [AlgebraicGeometry.IsReduced Z]
    {b : X ⟶ D.U} {π : X ⟶ Sp k} [LocallyOfFiniteType π] {B : AtlasAction D b π}
    (hc : A.SaturatedConnected) (hd : 0 < topologicalKrullDim Z)
    {i : Z ⟶ X} [IsFinite i] (hi : A.Equivariant B i)
    (hf : (closedPoints X \ (π.smoothLocus : Set X)).Finite) :
    let O := z.smoothLocus ⊓ i ⁻¹ᵁ π.smoothLocus
    Dense (O : Set Z) ∧ A.Saturated O ∧ Smooth (O.ι ≫ z) := by
  intro O
  have := LocallyOfFiniteType.jacobsonSpace π
  refine ⟨z.dense_smoothLocus_of_perfectField.inter_of_isOpen_right
    (dense_node_preimage hc hd i _ hf) (i ⁻¹ᵁ π.smoothLocus).isOpen,
    (IsolatedCentre.smooth_open A).inf (hi.saturated_preimage (IsolatedCentre.smooth_open B)),?_⟩
  rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
  exact top_unique fun x _ ↦ x.property.1

#print axioms node_not_isolated
#print axioms dense_node_preimage
#print axioms node_comparison_open
end Positive.Whole.Component52
end
