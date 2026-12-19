import WholeNormalLaws
import WholeNormalSmooth
import WholeNormalOpen
import WholeNormalFinite
import WholeNodeBaseChange
import WholeAffineNode
import WholeCoordinates
import CoarseOpen

/-! # The normalization in Proposition 4.2

Take the relative normalization of the smooth locus, not a modification
obtained by adjoining components. The atlas, the projection, its projective
coordinates and the dense isomorphism locus are over the same field. -/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Positive.Active
namespace Positive.Whole
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 6000

variable {F : Type} [Field F] {S Z : Scheme.{0}} {D : Atlas S}
  {a : Z ⟶ D.U} {π : Z ⟶ Sp F}

/-- The open, action and coordinates are data. In particular `p` is fixed
by the open immersion, not an extra map satisfying a birationality test. -/
structure NormalModification (A : AtlasAction D a π) where
  O : Z.Opens
  [qc : QuasiCompact O.ι]
  [smooth : Smooth (O.ι ≫ π)]
  stable : A.Saturated O
  dense : Dense (O : Set Z)
  normal : nnNormal O.ι.normalization
  [finite : IsFinite O.ι.fromNormalization]
  [onto : Surjective O.ι.fromNormalization]
  [iso : IsIso (O.ι.fromNormalization ∣_ O)]
  m : ℕ
  pos : 0 < m
  c : O.ι.normalization ⟶ PSpace (Fin m)
  closed : IsClosedImmersion (prod.lift O.ι.fromNormalization c)
  action : AtlasAction D (O.ι.fromNormalization ≫ a) (O.ι.fromNormalization ≫ π)
  equivariant : action.Equivariant A O.ι.fromNormalization

variable [CharZero F] [GroupoidLaws D]

/-- This construction uses no hypotheses on the period map. -/
theorem AtlasAction.normal_modification [IsAffine Z] [LocallyOfFiniteType π]
    [AlgebraicGeometry.IsReduced Z] [Mono (prod.lift π a)] (A : AtlasAction D a π) :
    ∃ M : NormalModification A, M.O = π.smoothLocus := by
  obtain ⟨O,hO,hd,hs,hq,ha⟩ := A.smooth_open_data
  have hf := Positive.Whole.nf_fromNormalization O.ι π
  have hn : nnNormal O.ι.normalization := Positive.Whole.nn_normalization π O.ι
  have hu := coarse_normalization_surjective O
  have hi := norm_open_restrict O
  obtain ⟨C,hC⟩ := A.normalization O ha
  obtain ⟨m,hm,c,hc⟩ := finite_coordinates O.ι.fromNormalization
  have hd' : Dense (O : Set Z) := by
    rw [← O.range_ι]
    exact O.ι.denseRange
  exact ⟨⟨O,A.saturated_of_hasAction O ha,hd',hn,m,hm,c,hc,C,hC⟩,hO⟩

/-- Start from the actual closed saturated node over the ground field and
allow an arbitrary cartesian choice of its presentation over the extension. -/
theorem normal_modification_baseChange {K : Type} [Field K] [CharZero K]
    [IsAffineHom D.p] [LocallyOfFiniteType D.p] {b : Sp K ⟶ S} {Z₀ : Scheme.{0}}
    {z : Z₀ ⟶ Sp K} {α : Z₀ ⟶ D.U} (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z₀]
    (hs : NodeSaturated D α z) {u : Z ⟶ Z₀} {f : Sp F ⟶ Sp K}
    (sq : IsPullback u π z f) :
    ∃ (_ : LocallyOfFiniteType π) (A : AtlasAction D (u ≫ α) π) (M : NormalModification A),
      M.O = π.smoothLocus := by
  obtain ⟨ha,hft,_⟩ := node_affine_finiteType_baseChange e sq
  have := node_isReduced_baseChange e sq
  have := mono_prod_lift_of_relative_closed e
  have := mono_prod_lift_baseChange α sq
  obtain ⟨A⟩ := atlasAction_baseChange_of_closed sq e hs
  exact ⟨hft,A,A.normal_modification⟩

#print axioms AtlasAction.normal_modification
#print axioms normal_modification_baseChange
end
end Positive.Whole
