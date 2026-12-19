import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import OAI.NumberTheory.Transcendence.Geo.Point.Basic

/-! # Positive dimension of a model containing a dense open of a cover -/

open AlgebraicGeometry CategoryTheory

namespace Positive.Whole

universe u

variable {U W V Y : Scheme.{u}} [IsLocallyNoetherian Y]

/-- If `U` has dense image in a Jacobson scheme `W` covering `V` by a closed
surjection, a locally quasi-finite map from `U` cannot land in a zero-dimensional
scheme when `V` has positive dimension. -/
theorem positive_model_of_dense [JacobsonSpace W] [CompactSpace U]
    (q : W ⟶ V) [UniversallyClosed q] [Surjective q]
    (i : U ⟶ W) [LocallyOfFiniteType i] (hi : DenseRange i)
    (j : U ⟶ Y) [LocallyQuasiFinite j] (hd : 0 < topologicalKrullDim V) :
    0 < topologicalKrullDim Y := by
  by_contra! hY
  have := IsLocallyArtinian.of_topologicalKrullDim_le_zero hY
  have := IsLocallyArtinian.of_locallyQuasiFinite j
  have : Finite U := finite_of_compact_of_discrete
  have hf := Set.finite_range i
  have hc : IsClosed (Set.range i) := by
    rw [← (Set.range i).biUnion_of_singleton]
    apply hf.isClosed_biUnion
    rintro _ ⟨x, rfl⟩
    exact i.closePoints_subset_preimage_closedPoints
      (show x ∈ closedPoints U from isClosed_singleton)
  have hr : Set.range i = Set.univ := hc.closure_eq.symm.trans hi.closure_range
  have : DiscreteTopology W := JacobsonSpace.discreteTopology (hf.subset (by rw [hr]; simp))
  have : DiscreteTopology V := by
    refine discreteTopology_iff_forall_isClosed.mpr fun s ↦ ?_
    rw [← q.surjective.image_preimage s]
    exact q.isClosedMap _ (isClosed_discrete _)
  exact hd.not_ge (topologicalKrullDim_zero_of_discreteTopology V)

/-- Over any field, a dense open of a finite surjective cover of a positive-dimensional
scheme has only positive-dimensional open models. Étaleness is unnecessary. -/
theorem positive_model {F : Type u} [Field F]
    (π : W ⟶ Sp F) [LocallyOfFiniteType π] [QuasiCompact π]
    (q : W ⟶ V) [IsFinite q] [Surjective q]
    (i : U ⟶ W) [IsOpenImmersion i] [IsDominant i]
    (j : U ⟶ Y) [IsOpenImmersion j] (hd : 0 < topologicalKrullDim V) :
    0 < topologicalKrullDim Y := by
  have := LocallyOfFiniteType.jacobsonSpace π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := QuasiCompact.compactSpace_of_compactSpace i
  exact positive_model_of_dense q i i.denseRange j hd

#print axioms positive_model_of_dense
#print axioms positive_model

end Positive.Whole
