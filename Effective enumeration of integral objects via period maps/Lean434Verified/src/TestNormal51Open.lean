import TestNormal51Direct
import PositiveRETNormalOpen
import WholeCompleteAction

/-! # Retaining only the sheets seen by a window

One open immersion into a cover of a smooth model is enough. Its image
need not be dense in that cover, nor meet every component of the base.
We first take its clopen support in the old cover. This is done *before*
pulling back to the comparison, which need not be smooth. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.TheoremSix.Isolated.Normal51
variable {X V W : Scheme.{0}}

/-- The open may meet any subset of the irreducible components. -/
theorem clopen_support (π : V ⟶ Sp ℂ) [Smooth π] (d : W ⟶ V) [IsOpenImmersion d] :
    ∃ (U : V.Opens) (_ : IsClosedImmersion U.ι) (i : W ⟶ U.toScheme),
      IsOpenImmersion i ∧ IsDominant i ∧ i ≫ U.ι = d ∧ (U : Set V) = closure (range d) := by
  have op := d.isOpenEmbedding.isOpen_range
  have ho : IsOpen (closure (range d)) := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    let C := irreducibleComponent x
    have hc := (π.isClopen_component_of_smooth (irreducibleComponent_mem_irreducibleComponents x)).2
    refine ⟨C,?_,hc,mem_irreducibleComponent⟩
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hx C hc mem_irreducibleComponent
    intro z hz
    rw [mem_closure_iff]
    intro T ht hzt
    have hC : IsIrreducible C := isIrreducible_irreducibleComponent
    obtain ⟨u,_,hu,hu'⟩ := hC.2 T (range d) ht op ⟨z,hz,hzt⟩ ⟨y,hy,hy'⟩
    exact ⟨u,hu,hu'⟩
  let U : V.Opens := ⟨closure (range d),ho⟩
  have sd : range d ⊆ range U.ι := by rw [U.range_ι]; exact subset_closure
  let i := IsOpenImmersion.lift U.ι d sd
  have hi : i ≫ U.ι = d := IsOpenImmersion.lift_fac ..
  refine ⟨U,.of_isPreimmersion _ (by rw [U.range_ι]; exact isClosed_closure),i,by infer_instance,
    ⟨?_⟩,hi,rfl⟩
  intro z
  rw [U.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image]
  rw [← Set.range_comp,show (⇑U.ι ∘ ⇑i) = ⇑(i ≫ U.ι) from rfl,hi]
  exact z.property

/-- Integral lifting on a dense open of a disconnected normal scheme.
Apply `ret_normal_open` separately on each actual clopen component. -/
theorem normal_open_llp [IsLocallyNoetherian X] (hn : nnNormal X)
    (d : W ⟶ X) [IsOpenImmersion d] [QuasiCompact d] [IsDominant d] : IntegralLLP d := by
  have := @isReduced_of_isReduced_stalk X (by
    intro x
    have : IsDomain (X.presheaf.stalk x) := (hn x).1
    infer_instance)
  let U : X → X.Opens := fun x ↦ ⟨irreducibleComponent x,
    (Scheme.isClopen_component (X := X) (fun y ↦ (hn y).1)
      (irreducibleComponent_mem_irreducibleComponents x)).isOpen⟩
  have hU : iSup U = ⊤ := top_unique fun x _ ↦ (le_iSup U x : U x ≤ _) mem_irreducibleComponent
  rw [IntegralLLP.iff_isIso]
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme) U hU ?_
  intro x
  have : IrreducibleSpace (U x).toScheme := isIrreducible_iff_irreducibleSpace.mp
    (show IsIrreducible (U x : Set X) from isIrreducible_irreducibleComponent)
  have := isReduced_of_isOpenImmersion (U x).ι
  have := isIntegral_of_irreducibleSpace_of_isReduced (U x).toScheme
  let g := pullback.snd d (U x).ι
  have : IsDominant g := isDominant_fst_of_isPullback_open
    (IsPullback.of_hasPullback d (U x).ι).flip (U x).ι.isOpenMap
  have hd : DenseRange g.opensRange.ι := by
    rw [DenseRange,g.opensRange.range_ι]; exact g.denseRange
  have hg : IntegralLLP g := by
    have e := (IntegralLLP.of_isIso g.isoOpensRange.hom).comp
      (ret_normal_open (nnNormal_of_open (U x).ι hn) g.opensRange hd)
    rwa [g.isoOpensRange_hom_ι] at e
  change IsIso (d.fromNormalization ∣_ U x)
  rw [← (isPullback_morphismRestrict d.fromNormalization (U x)).flip.isoPullback_hom_snd]
  have : IsIso (pullback.snd d.fromNormalization (U x).ι) := by
    rw [← isIso_comp_left_iff (d.normalizationPullback (U x).ι),
      Scheme.Hom.normalizationPullback_snd,← IntegralLLP.iff_isIso]
    exact hg
  infer_instance
end Positive.TheoremSix.Isolated.Normal51
