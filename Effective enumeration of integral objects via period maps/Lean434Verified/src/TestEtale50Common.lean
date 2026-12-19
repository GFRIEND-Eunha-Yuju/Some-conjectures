import TestEtale50Extend

/-! # A common modification carrying the finite étale transport of §6

The input cover lives over the possibly non-equivariant model. Its only
transport input is on the inverse of the specified good open. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Etale50
open Strict46 Strict49
variable {S X Y Z V : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ Sp ℂ}
  {b : Z ⟶ D.U} {σ : Z ⟶ Sp ℂ} {O : X.Opens}
  {A : AtlasAction D a π} {G : AtlasAction D b σ}
  {k : Z ⟶ X} [IsIso (k ∣_ O)] {p : Y ⟶ X} [IsIso (p ∣_ O)]

/-- On the locus of isomorphism the inverse section is already equivariant.
In particular no comparison of arrow actions on the old model is required. -/
theorem section_equivariant (hO : A.Saturated O) (hg : G.Equivariant A k) :
    (A.restrict hO).Equivariant G (sectionOver k O) := by
  intro P s x y h
  have sq := sectionOver_cartesian k O
  have eq := sq.w.trans (Category.id_comp _)
  obtain ⟨z,hz,h'⟩ := G.lift_graph hg.anchor (hg.operator hg.anchor)
    (A.restrict_equivariant hO h) (𝟙 _) (x ≫ sectionOver k O)
      (by rw [Category.assoc,eq,Category.id_comp])
  rw [Category.id_comp] at hz h'
  have e : z = y ≫ sectionOver k O := unique_over_open sq hz (by rw [Category.assoc,eq])
  rwa [e] at h'

private theorem normal_square {U : Scheme.{0}} (j : U ⟶ Z) [IsOpenImmersion j]
    [QuasiCompact j] [QuasiSeparated j] :
    IsPullback j.toNormalization (𝟙 U) j.fromNormalization j := by
  have := norm_open j
  let l := pullback.lift j.toNormalization (𝟙 U)
    (j.toNormalization_fromNormalization.trans (Category.id_comp j).symm)
  have : IsIso l := (isIso_comp_right_iff l (pullback.snd j.fromNormalization j)).mp
    (by rw [show l ≫ _ = 𝟙 U from pullback.lift_snd ..]; infer_instance)
  exact .of_iso_pullback ⟨j.toNormalization_fromNormalization.trans (Category.id_comp j).symm⟩
    (asIso l) (pullback.lift_fst ..) (pullback.lift_snd ..)

/-- A single finite normal comparison with the strict modification, chosen
before any finite étale cover. The inverse section is cartesian, not just an
agreement at generic points. -/
structure Common (A : AtlasAction D a π) (G : AtlasAction D b σ) (k : Z ⟶ X)
    (O : X.Opens) (hO : A.Saturated O) where
  N : Scheme.{0}
  n : N ⟶ Z
  t : O.toScheme ⟶ N
  finite : IsFinite n
  surj : Surjective n
  normal : ∀ x : N, IsDomain (N.Os x) ∧ IsIntegrallyClosed (N.Os x)
  red : AlgebraicGeometry.IsReduced N
  cart : IsPullback t (𝟙 O.toScheme) (n ≫ k) O.ι
  dom : IsDominant t
  llp : IntegralLLP t
  H : AtlasAction D (n ≫ b) (n ≫ σ)
  down : H.Equivariant G n
  up : (A.restrict hO).Equivariant H t
  unique : ∀ H' : AtlasAction D (n ≫ b) (n ≫ σ), H'.Equivariant G n →
    (A.restrict hO).Equivariant H' t → H' = H

theorem common [LocallyOfFiniteType π] [LocallyOfFiniteType k]
    (hO : A.Saturated O) (hg : G.Equivariant A k)
    (hs : Smooth (O.ι ≫ π)) (hd : Dense (k ⁻¹' (O : Set X))) :
    Nonempty (Common A G k O hO) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  let j := sectionOver k O
  have sj := sectionOver_cartesian k O
  have : IsOpenImmersion j := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    sj.flip inferInstance
  have : QuasiCompact j := MorphismProperty.of_isPullback (P := @QuasiCompact) sj.flip inferInstance
  have : IsDominant j := ⟨by rw [DenseRange, IsolatedCentre.range_section]; exact hd⟩
  have : Smooth (j ≫ k ≫ π) := by rw [← Category.assoc,sj.w,Category.id_comp]; exact hs
  have : IsFinite j.fromNormalization := nf_fromNormalization j (k ≫ π)
  have hn := nn_normalization (k ≫ π) j
  have : AlgebraicGeometry.IsReduced j.normalization := by
    refine @isReduced_of_isReduced_stalk j.normalization fun x ↦ ?_
    have : IsDomain (j.normalization.presheaf.stalk x) := (hn x).1
    infer_instance
  have : IsDominant (j.toNormalization ≫ j.fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]; infer_instance
  have := IsDominant.of_comp j.toNormalization j.fromNormalization
  have e : (A.restrict hO).Equivariant G (j.toNormalization ≫ j.fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]; exact section_equivariant hO hg
  obtain ⟨H,⟨h1,h2⟩,hu⟩ := extend G j.fromNormalization j.toNormalization (A.restrict hO)
    (IntegralLLP.toNormalization j) e
  have cart := (normal_square j).paste_vert sj
  rw [Category.id_comp] at cart
  exact ⟨⟨_,j.fromNormalization,j.toNormalization,inferInstance,inferInstance,hn,inferInstance,
    cart,inferInstance,IntegralLLP.toNormalization j,H,h1,h2,fun H' f g ↦ hu H' ⟨f,g⟩⟩⟩

namespace Common
omit [IsIso (k ∣_ O)]
variable {hO : A.Saturated O} (F : Common A G k O hO) {r : Z ⟶ Y}
  {W : Scheme.{0}} {c : W ⟶ D.U} {ρ : W ⟶ Sp ℂ}

/-- The actual square over the old model, even when that model has no
arrow action. -/
theorem old_square (hr : r ≫ p = k) :
    F.t ≫ F.n ≫ r = sectionOver p O := by
  apply unique_over_open (sectionOver_cartesian p O) (i := 𝟙 _)
  · rw [Category.assoc,Category.assoc,hr,F.cart.w]
  · exact (sectionOver_cartesian p O).w

/-- One and the same pullback cover works on the entire comparison. Its
transport exists uniquely, and restricts to the prescribed open action via
the canonical cartesian map, for *any* presentation of the restricted cover. -/
theorem transport [LocallyOfFiniteType π] (hr : r ≫ p = k) (e : V ⟶ Y) [IsFinite e] [Etale e]
    {d : W ⟶ V} {w : W ⟶ O.toScheme} (sw : IsPullback d w e (sectionOver p O))
    (C : AtlasAction D c ρ) (hc : C.Equivariant A (w ≫ O.ι)) :
    let m := F.n ≫ r
    let q := pullback.snd e m
    IsFinite q ∧ Etale q ∧ (Surjective e → Surjective q) ∧
    ∃ l : W ⟶ pullback e m, l ≫ pullback.fst e m = d ∧ IsPullback l w q F.t ∧
      ∃! L : AtlasAction D (q ≫ F.n ≫ b) (q ≫ F.n ≫ σ),
        L.Equivariant F.H q ∧ C.Equivariant L l := by
  let m := F.n ≫ r
  let q := pullback.snd e m
  have ht : F.t ≫ m = sectionOver p O := F.old_square hr
  let l := pullback.lift d (w ≫ F.t) (by rw [Category.assoc,ht,sw.w] : d ≫ e = (w ≫ F.t) ≫ m)
  have hf : l ≫ pullback.fst e m = d := pullback.lift_fst ..
  have sq : IsPullback l w q F.t := by
    apply IsPullback.of_right _ (pullback.lift_snd ..) (IsPullback.of_hasPullback e m)
    rw [hf,ht]; exact sw
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : QuasiCompact F.t := MorphismProperty.of_isPullback (P := @QuasiCompact) F.cart.flip inferInstance
  have : IsOpenImmersion F.t := MorphismProperty.of_isPullback (P := @IsOpenImmersion) F.cart.flip inferInstance
  have := F.dom
  have : IsDominant l := isDominant_fst_of_isPullback_open sq q.isOpenMap
  have : QuasiCompact l := MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  have : IsOpenImmersion l := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  have := F.red
  have := Smooth.isReduced q
  have h : C.Equivariant F.H (l ≫ q) := by
    rw [sq.w]
    intro P s x y u
    rw [← Category.assoc,← Category.assoc]
    apply F.up
    rw [A.carries_restrict_iff hO,Category.assoc,Category.assoc]
    exact hc u
  exact ⟨inferInstance,inferInstance,fun _ ↦ inferInstance,l,hf,sq,
    extend F.H q l C (F.llp.base_change sq.flip) h⟩
end Common
#print axioms common
#print axioms Common.transport
end Positive.TheoremSix.Isolated.Etale50
