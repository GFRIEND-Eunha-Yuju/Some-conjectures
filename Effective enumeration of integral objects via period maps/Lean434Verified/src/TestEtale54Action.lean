import TestEtale54Cartesian
import TestComponent54NormalSupport

/-! # Extend the sheet action to a finite étale surjection of the given normal model
Only the support of the chart needs to meet the cover. We extend relative to
the action on M itself, without assigning an action to the clopen support.
The comparison square gives integral lifting for the actual open d, not just
for its image on the base. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue Q478.Cover
open Positive.TheoremSix.Isolated HypothesisCut
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 850000
namespace Positive.TheoremSix.Isolated.Etale54
variable {S M T V W : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {b : M ⟶ D.U} {σ : M ⟶ Sp ℂ} {c : W ⟶ D.U} {ρ : W ⟶ Sp ℂ}

/-- The same completion works for a cartesian restriction and for a dense
sheet in the support of a non-cartesian restriction. -/
private theorem complete_dense [AlgebraicGeometry.IsNoetherian M] (hn : nnNormal M)
    (B : AtlasAction D b σ) (q : V ⟶ M) [IsFinite q] [Etale q]
    (d : W ⟶ V) [IsOpenImmersion d] [IsDominant d] (ll : IntegralLLP d)
    {k : W ⟶ M} (eq : d ≫ q = k) (C : AtlasAction D c ρ) (hc : C.Equivariant B k) :
    ∃ (Z : Scheme.{0}) (q : Z ⟶ M) (_ : IsFinite q) (_ : Etale q) (_ : Surjective q)
      (L : AtlasAction D (q ≫ b) (q ≫ σ)) (_ : L.Equivariant B q)
      (l : W ⟶ Z), IsOpenImmersion l ∧ C.Equivariant L l ∧ l ≫ q = k := by
  have he : C.Equivariant B (d ≫ q) := by rw [eq]; exact hc
  have := @isReduced_of_isReduced_stalk M (by
    intro x
    have : IsDomain (M.presheaf.stalk x) := (hn x).1
    infer_instance)
  have := Smooth.isReduced q
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have := QuasiCompact.compactSpace_of_compactSpace q
  have : AlgebraicGeometry.IsNoetherian V := {}
  obtain ⟨L,⟨hL,hc'⟩,_⟩ := Etale50.extend B q d C ll he
  obtain ⟨K,_,_,hf,het,hs,G,hG,hIn,_⟩ := hL.complete rfl
  refine ⟨_,_,hf,het,hs,G,hG,d ≫ coprod.inl,by infer_instance,?_,?_⟩
  · intro P s x y z
    simpa only [Category.assoc] using hIn (hc' z)
  · rw [Category.assoc,coprod.inl_desc]; exact eq

/-- Complete only after the dense extension; no saturation hypothesis on U,
no smoothness of M or V, and no surjectivity hypothesis on f. -/
theorem complete_cartesian [AlgebraicGeometry.IsNoetherian M] (hn : nnNormal M)
    (B : AtlasAction D b σ) {U : M.Opens} [IsClosedImmersion U.ι]
    {j : T ⟶ U.toScheme} [IsOpenImmersion j] [IsDominant j]
    {f : V ⟶ U.toScheme} [IsFinite f] [Etale f] {d : W ⟶ V} {w : W ⟶ T}
    (sq : IsPullback d w f j) (C : AtlasAction D c ρ) (hc : C.Equivariant B (w ≫ j ≫ U.ι)) :
    ∃ (Z : Scheme.{0}) (q : Z ⟶ M) (_ : IsFinite q) (_ : Etale q) (_ : Surjective q)
      (L : AtlasAction D (q ≫ b) (q ≫ σ)) (_ : L.Equivariant B q)
      (l : W ⟶ Z), IsOpenImmersion l ∧ C.Equivariant L l ∧ l ≫ q = w ≫ j ≫ U.ι := by
  have := LocallyOfFiniteType.isLocallyNoetherian U.ι
  have := QuasiCompact.compactSpace_of_compactSpace U.ι
  have : AlgebraicGeometry.IsNoetherian U.toScheme := {}
  have ll := (Normal51.normal_open_llp (nnNormal_of_open U.ι hn) j).base_change sq.flip
  have : IsOpenImmersion d := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip
    inferInstance
  have : IsDominant d := isDominant_fst_of_isPullback_open sq f.isOpenMap
  let q := f ≫ U.ι
  have eq : d ≫ q = w ≫ j ≫ U.ι := by unfold q; rw [← Category.assoc,sq.w,Category.assoc]
  exact complete_dense hn B q d ll eq C hc

/-- Over a normal finite type complex scheme, smooth base change preserves
normality. Pull back the integral lifting property of the smooth locus, then
identify the relative normalization of this smooth source with V itself. -/
theorem normal_of_smooth_map (σ : M ⟶ Sp ℂ) [IsSFT σ] (hn : nnNormal M)
    (f : V ⟶ M) [Smooth f] : nnNormal V := by
  have := @isReduced_of_isReduced_stalk M (by
    intro x
    have : IsDomain (M.presheaf.stalk x) := (hn x).1
    infer_instance)
  have := LocallyOfFiniteType.isLocallyNoetherian σ
  have := QuasiCompact.compactSpace_of_compactSpace σ
  have : AlgebraicGeometry.IsNoetherian M := {}
  let O := σ.smoothLocus
  have : IsDominant O.ι := ⟨by rw [DenseRange,O.range_ι]; exact σ.dense_smoothLocus_of_perfectField⟩
  have : Smooth (O.ι ≫ σ) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  let i := pullback.fst f O.ι
  have : Smooth (i ≫ f ≫ σ) := by
    unfold i; rw [← Category.assoc,pullback.condition,Category.assoc]; infer_instance
  have ll : IntegralLLP i := (Normal51.normal_open_llp hn O.ι).base_change
    (IsPullback.of_hasPullback f O.ι).flip
  have := (IntegralLLP.iff_isIso _).mp ll
  exact nn_iso i.fromNormalization (Component52.normal_smooth_factor (f ≫ σ) i)

/-- A non-cartesian open, possibly missing whole components, can also be
used: first take its clopen support on the normal finite étale source. -/
theorem complete_open [IsSFT σ] (hn : nnNormal M) (B : AtlasAction D b σ)
    (f : V ⟶ M) [IsFinite f] [Etale f] (d : W ⟶ V) [IsOpenImmersion d]
    (C : AtlasAction D c ρ) (hc : C.Equivariant B (d ≫ f)) :
    ∃ (Z : Scheme.{0}) (q : Z ⟶ M) (_ : IsFinite q) (_ : Etale q) (_ : Surjective q)
      (L : AtlasAction D (q ≫ b) (q ≫ σ)) (_ : L.Equivariant B q)
      (l : W ⟶ Z), IsOpenImmersion l ∧ C.Equivariant L l ∧ l ≫ q = d ≫ f := by
  have := LocallyOfFiniteType.isLocallyNoetherian σ
  have := QuasiCompact.compactSpace_of_compactSpace σ
  have : AlgebraicGeometry.IsNoetherian M := {}
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have hV := normal_of_smooth_map σ hn f
  obtain ⟨U,hU,j,hj,dj,eq,_⟩ := Component52.normal_clopen_support hV d
  have := LocallyOfFiniteType.isLocallyNoetherian U.ι
  have := QuasiCompact.compactSpace_of_compactSpace (U.ι ≫ f ≫ σ)
  have : AlgebraicGeometry.IsNoetherian U.toScheme := {}
  have ll := Normal51.normal_open_llp (nnNormal_of_open U.ι hV) j
  exact complete_dense hn B (U.ι ≫ f) j ll (by rw [← Category.assoc,eq]) C hc

#print axioms complete_cartesian
#print axioms normal_of_smooth_map
#print axioms complete_open
end Positive.TheoremSix.Isolated.Etale54
end
