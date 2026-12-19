import TestComponent54Sheet
import TestSplit52Patch

/-! # Normalization and transport over a prescribed dense saturated open
For a strict transform the isomorphism open may omit smooth points of the
node. All three maps here use exactly the chosen open, not its enlargement. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue Q478.Cover
open Positive.TheoremSix.Isolated HypothesisCut
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Component52
open Strict46 Strict49 Normal51

variable {S X : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ Sp ℂ}

/-- The dense saturated open is supplied by the strict transform. -/
theorem normalization_on [GroupoidLaws D] [IsAffine X] [LocallyOfFiniteType π]
    [AlgebraicGeometry.IsReduced X] [Mono (prod.lift π a)] (C : AtlasAction D a π)
    (O : X.Opens) (hO : O ≤ π.smoothLocus) (ds : Dense (O : Set X)) (sat : C.Saturated O) :
    ∃ N : NormalModification C, N.O = O := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsDominant O.ι := ⟨by rw [DenseRange,O.range_ι]; exact ds⟩
  have : Smooth (O.ι ≫ π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ hO x.property
  have ha : HasAction D (O.ι ≫ a) (O.ι ≫ π) := by
    apply action_on_invariant_open (D := D) C.act C.over C.source
    exact sat
  have hf := Positive.Whole.nf_fromNormalization O.ι π
  have hn : nnNormal O.ι.normalization := Positive.Whole.nn_normalization π O.ι
  have hu := coarse_normalization_surjective O
  have hi := norm_open_restrict O
  obtain ⟨E,hE⟩ := C.normalization O ha
  obtain ⟨m,hm,c,hc⟩ := finite_coordinates O.ι.fromNormalization
  exact ⟨⟨O,sat,ds,hn,m,hm,c,hc,E,hE⟩,rfl⟩

end Positive.Whole.Component52
namespace Positive.Whole.Split52
open private patch_operator patch_action from TestSplit52Patch
attribute [local instance] NormalModification.qc FinitePatch.inc

/-- The actual finite patch maps equivariantly into the prescribed
isomorphism open, with invariant quotient map on arbitrary scheme-valued tests. -/
theorem isolatedChart_on {S X : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
    {π : X ⟶ Sp ℂ} [IsAffine X] [LocallyOfFiniteType π] {a : X ⟶ D.U}
    {A : AtlasAction D a π} (N : NormalModification A) {b : Sp ℂ ⟶ S}
    (e : π ≫ b = a ≫ D.p) [IsClosedImmersion (pullback.lift π a e)]
    {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} (P : RelativeScalarAtlas D b J)
    (B : N.IsolatedChart e P) :
    let i := B.Q.v.hom ≫ B.C.e.hom ≫ N.O.ι.fromNormalization
    ∃ E : AtlasAction D (i ≫ a) B.Q.T.π, E.Equivariant A i ∧ IsOpenImmersion i ∧
      i ≫ π = B.Q.T.π ∧ Set.range i ⊆ (N.O : Set X) ∧
      (∀ {Y : Scheme.{0}} {r : Y ⟶ D.R} {x y : Y ⟶ B.Q.T.X},
        Carries E.act r x y → y ≫ B.Q.g.hom = x ≫ B.Q.g.hom) := by
  intro i
  have hsub : Set.range i ⊆ (N.O : Set X) := by
    rintro _ ⟨x,rfl⟩
    exact B.inside (Set.mem_range_self x)
  have hi : IsOpenImmersion i := by
    unfold i
    rw [← Category.assoc]
    apply window_open_of_normalization
    rw [Category.assoc,N.O.range_ι]
    exact hsub
  have hπ : i ≫ π = B.Q.T.π := by
    have he : B.C.e.hom ≫ N.O.ι.fromNormalization ≫ π = B.C.complex.base := B.C.e.over
    unfold i
    rw [Category.assoc,Category.assoc,he]
    exact B.Q.v.over
  have := mono_prod_lift_of_relative_closed e
  obtain ⟨hs,ht⟩ := N.part_cartesian e B.C
  obtain ⟨f,hf,hg⟩ := patch_operator hs.w ht B.Q.v.hom B.Q.g.hom (i ≫ a)
    (by simp only [i,Category.assoc]) B.Q.orbit.action
  obtain ⟨E,eqv,inv⟩ := patch_action A i hπ B.Q.g.hom B.Q.O.π B.Q.g.over f hf hg
  exact ⟨E,eqv,hi,hπ,hsub,inv⟩

end Positive.Whole.Split52
namespace Positive.Whole.Component52
open Strict46 Strict49 Normal51
variable {X M : Scheme.{0}} {π : X ⟶ Sp ℂ} {p : M ⟶ X}
  {O : X.Opens} [IsIso (p ∣_ O)] [IsSFT (p ≫ π)]
  {T B : SchFT ℂ}

/-- The support is both closed and open, even if singular. -/
theorem normal_support_on (hn : nnNormal M) (t : T ⟶ B) (k : B.X ⟶ X) [IsFinite k] (hk : k ≫ π = B.π)
    [IsOpenImmersion (t.hom ≫ k)] (hr : range (t.hom ≫ k) ⊆ (O : Set X)) :
    ∃ (U : M.Opens) (_ : IsClosedImmersion U.ι) (j : T.X ⟶ U.toScheme) (q : U.toScheme ⟶ B.X),
      IsOpenImmersion j ∧ IsDominant j ∧ j ≫ q = t.hom ∧ q ≫ k = U.ι ≫ p ∧
      q ≫ B.π = U.ι ≫ p ≫ π ∧ j ≫ U.ι ≫ p = t.hom ≫ k := by
  let w := IsOpenImmersion.lift O.ι (t.hom ≫ k) (by rw [O.range_ι]; exact hr)
  let d := w ≫ sectionOver p O
  have hd : d ≫ p = t.hom ≫ k := by
    unfold d
    rw [Category.assoc,(sectionOver_cartesian p O).w,Category.id_comp]
    exact IsOpenImmersion.lift_fac ..
  have : IsOpenImmersion (sectionOver p O) := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) (sectionOver_cartesian p O).flip inferInstance
  have : IsOpenImmersion d := by unfold d w; infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian (p ≫ π)
  obtain ⟨U,hU,j,hj,dj,je,-⟩ := normal_clopen_support hn d
  let σ := U.ι ≫ p ≫ π
  have := LocallyOfFiniteType.isLocallyNoetherian σ
  have := QuasiCompact.compactSpace_of_compactSpace σ
  have : AlgebraicGeometry.IsNoetherian U.toScheme := {}
  have ll := normal_open_llp (nnNormal_of_open U.ι hn) j
  have fac : j ≫ U.ι ≫ p = t.hom ≫ k := by rw [← Category.assoc,je,hd]
  obtain ⟨q,hq,eq⟩ := ll.lift (i := k) (a := t.hom) (b := U.ι ≫ p) fac.symm
  refine ⟨U,hU,j,q,hj,dj,hq,eq,?_,fac⟩
  rw [← hk,← Category.assoc,eq,Category.assoc]

#print axioms normalization_on
#print axioms Split52.isolatedChart_on
#print axioms normal_support_on
end Positive.Whole.Component52
end
