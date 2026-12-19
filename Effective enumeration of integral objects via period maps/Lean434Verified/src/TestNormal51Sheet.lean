import TestNormal51Open

/-! # Extend an action from just one old resolution window

The open need not be cartesian over the node or dense on the resolution.
The closure operation is on sheets, not on their images in the node. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.TheoremSix.Isolated.Normal51.Direct
variable {S X V W : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ Sp ℂ}
  {A : AtlasAction D a π} {O : X.Opens} {P : Resolution.Model (O.ι ≫ π)} {p : P.Y ⟶ X}
  (F : Direct A O p P.j) {c : W ⟶ D.U} {ρ : W ⟶ Sp ℂ}

/-- After truncating the old cover to the components actually hit by the
open sheet, the lifted open on the comparison has integral lifting. -/
theorem lift_dense [IsSFT π] (e : V ⟶ P.Y) [IsFinite e] [Etale e]
    (d : W ⟶ V) [IsOpenImmersion d] [IsDominant d] (w : W ⟶ O.toScheme)
    (eq : d ≫ e = w ≫ P.j) :
    ∃ l : W ⟶ pullback e F.m, IsOpenImmersion l ∧ IsDominant l ∧ IntegralLLP l ∧
      l ≫ pullback.fst e F.m = d ∧ l ≫ pullback.snd e F.m = w ≫ F.t := by
  let a₀ := pullback.fst e P.j
  let w₀ := pullback.snd e P.j
  let i := pullback.lift d w eq
  have hi : i ≫ a₀ = d := pullback.lift_fst ..
  have : IsOpenImmersion (i ≫ a₀) := hi.symm ▸ inferInstanceAs (IsOpenImmersion d)
  have : IsDominant (i ≫ a₀) := hi.symm ▸ inferInstanceAs (IsDominant d)
  have := IsOpenImmersion.of_comp i a₀
  have := IsDominant.of_comp_of_isOpenImmersion i a₀
  let τ := a₀ ≫ e ≫ P.π
  have : Smooth τ := by unfold τ; infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian τ
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have := QuasiCompact.compactSpace_of_compactSpace (e ≫ P.π)
  have := LocallyOfFiniteType.isLocallyNoetherian (e ≫ P.π)
  have : AlgebraicGeometry.IsNoetherian V := {}
  have := a₀.isOpenEmbedding.isInducing.noetherianSpace
  have : AlgebraicGeometry.IsNoetherian (pullback e P.j) := {}
  have li := normal_open_llp (fun x ↦ ⟨(τ.smoothAt x).isDomain,normal_of_smooth τ x⟩) i
  have ht : IsOpenImmersion F.t := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    F.cart.flip inferInstance
  let q := pullback.snd e F.m
  let k := pullback.lift a₀ (w₀ ≫ F.t) (by
    rw [Category.assoc,F.old]; exact pullback.condition : a₀ ≫ e = (w₀ ≫ F.t) ≫ F.m)
  have hk : k ≫ pullback.fst e F.m = a₀ := pullback.lift_fst ..
  have sq : IsPullback k w₀ q F.t := by
    apply IsPullback.of_right _ (pullback.lift_snd ..) (IsPullback.of_hasPullback e F.m)
    rw [hk,F.old]; exact IsPullback.of_hasPullback e P.j
  have : IsOpenImmersion k := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip ht
  have := F.proj
  have := IsProjective.isProper F.q
  have := LocallyOfFiniteType.isLocallyNoetherian (F.q ≫ π)
  have := QuasiCompact.compactSpace_of_compactSpace (F.q ≫ π)
  have : AlgebraicGeometry.IsNoetherian F.N := {}
  have := F.dense
  have : IsDominant k := isDominant_fst_of_isPullback_open sq q.isOpenMap
  refine ⟨i ≫ k,by infer_instance,by infer_instance,li.comp (F.llp.base_change sq.flip),?_,?_⟩
  · rw [Category.assoc,hk,hi]
  · change (i ≫ k) ≫ q = _
    rw [Category.assoc,sq.w,← Category.assoc,show i ≫ w₀ = w from pullback.lift_snd ..]

/-- No action is needed on the old model or on the rest of its cover.
We recover the open sheet *as an open immersion*, not just on points. -/
theorem extend_sheet [GroupoidLaws D] [IsSFT π] (e : V ⟶ P.Y) [IsFinite e] [Etale e]
    (d : W ⟶ V) [IsOpenImmersion d] (w : W ⟶ O.toScheme) (eq : d ≫ e = w ≫ P.j)
    (C : AtlasAction D c ρ) (hc : C.Equivariant A (w ≫ O.ι)) :
    ∃ (Z : Scheme.{0}) (q : Z ⟶ F.N) (_ : IsFinite q) (_ : Etale q) (_ : Surjective q)
      (B : AtlasAction D (q ≫ F.q ≫ a) (q ≫ F.q ≫ π)) (_ : B.Equivariant F.H q)
      (l : W ⟶ Z), IsOpenImmersion l ∧ C.Equivariant B l ∧ l ≫ q = w ≫ F.t := by
  obtain ⟨U,hU,i,hi,di,ei,_⟩ := clopen_support (e ≫ P.π) d
  let e₀ := U.ι ≫ e
  obtain ⟨l,hl,dl,ll,_,h⟩ := F.lift_dense e₀ i w (by rw [← Category.assoc,ei,eq])
  let q := pullback.snd e₀ F.m
  have he : C.Equivariant F.H (l ≫ q) := by
    rw [h]
    intro T r x y k
    rw [← Category.assoc,← Category.assoc]
    apply F.up
    rw [A.carries_restrict_iff F.stable,Category.assoc,Category.assoc]
    exact hc k
  have := F.red
  have := Smooth.isReduced q
  have := F.proj
  have := IsProjective.isProper F.q
  have := LocallyOfFiniteType.isLocallyNoetherian (q ≫ F.q ≫ π)
  have := QuasiCompact.compactSpace_of_compactSpace (q ≫ F.q ≫ π)
  have : AlgebraicGeometry.IsNoetherian (pullback e₀ F.m) := {}
  obtain ⟨L,⟨hL,hc'⟩,_⟩ := Etale50.extend F.H q l C ll he
  obtain ⟨K,_,_,hf,het,hs,B,hB,hIn,_⟩ := hL.complete rfl
  refine ⟨_,_,hf,het,hs,B,hB,l ≫ coprod.inl,by infer_instance,?_,?_⟩
  · intro T r x y z
    simpa only [Category.assoc] using hIn (hc' z)
  · rw [Category.assoc,coprod.inl_desc]; exact h
end Positive.TheoremSix.Isolated.Normal51.Direct
