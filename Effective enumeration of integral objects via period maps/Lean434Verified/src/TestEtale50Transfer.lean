import TestEtale50Compare

/-! # A finite étale cover on one and the same comparison

The input consists of a cover on the old model and transport on its
restriction.  The two comparison squares, the action on the normal model
and the isomorphism on the smooth arrow model all use that cover. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.Resolved Q478.Res.Glue
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Etale50
open Strict46 Strict49
variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {Y V W : Scheme.{0}}
  {O : B.U.Opens} {p : Y ⟶ B.U} {ρ : W ⟶ Sp ℂ}

/-- For this anchor the base action is forced. -/
theorem on_base {w : W ⟶ O.toScheme} (C : AtlasAction B (w ≫ O.ι) ρ) :
    C.Equivariant (trivialAction I) (w ≫ O.ι) := by
  intro P r x y h
  refine ⟨(C.ends h).1.trans (Category.comp_id _).symm,?_⟩
  rw [show (trivialAction I).act = pullback.fst B.t (𝟙 B.U) ≫ B.s from rfl,pullback.lift_fst_assoc]
  exact (C.ends h).2.1.symm

namespace Stage
variable (A : Stage I O p) (e : V ⟶ Y)

abbrev j := @sectionOver _ _ p O A.iso
abbrev m := A.F.n ≫ A.E.r
abbrev q := pullback.snd e A.m
abbrev v := pullback.fst (A.q e) A.T.u
abbrev f := pullback.snd (A.q e) A.T.u
abbrev anchor := A.F.n ≫ A.E.K.π
abbrev baseMap := A.F.n ≫ A.E.K.π ≫ I.obj.π

/-- The two covers, their geometric projections, the prescribed open, the
strict atlas square, and both orientations of the resolved correspondence. -/
structure Transfer (A : Stage I O p) (e : V ⟶ Y) (d : W ⟶ V) (w : W ⟶ O.toScheme)
    (C : AtlasAction B (w ≫ O.ι) ρ) where
  finite : IsFinite (A.q e)
  etale : Etale (A.q e)
  smoothFinite : IsFinite (A.f e)
  smoothEtale : Etale (A.f e)
  onto : Surjective e → Surjective (A.q e) ∧ Surjective (A.f e)
  cart : IsPullback (A.v e) (A.f e) (A.q e) A.T.u
  old : IsPullback (A.v e ≫ pullback.fst e A.m) (A.f e) e (A.T.u ≫ A.m)
  projective : IsProjective (A.v e)
  surj : Surjective (A.v e)
  llp : IntegralLLP (A.v e)
  l : W ⟶ pullback e A.m
  oldLeg : l ≫ pullback.fst e A.m = d
  restricted : IsPullback l w (A.q e) A.F.t
  g : W ⟶ pullback (A.q e) A.T.u
  agrees : g ≫ A.v e = l
  restrictedSmooth : IsPullback g w (A.f e) A.T.M.j
  L : AtlasAction B (A.q e ≫ A.anchor) (A.q e ≫ A.baseMap)
  equiv : L.Equivariant A.F.H (A.q e)
  prescribed : C.Equivariant L l
  unique : ∀ L' : AtlasAction B (A.q e ≫ A.anchor) (A.q e ≫ A.baseMap),
    L'.Equivariant A.F.H (A.q e) → C.Equivariant L' l → L' = L
  normalBoth : Both A.F.H
  coverBoth : Both L
  square : coverBoth.iso.hom ≫ down B.s A.anchor (A.q e) =
    down B.t A.anchor (A.q e) ≫ normalBoth.iso.hom
  arrow : pullback A.arrows.target (A.f e) ≅ pullback A.arrows.source (A.f e)
  forward : Graph L (A.v e) A.arrows.d arrow.hom
  backward : Graph L (A.v e) (A.arrows.d ≫ B.inv) arrow.inv

theorem transfer [GroupoidLaws B] [IsFinite e] [Etale e] {d : W ⟶ V} {w : W ⟶ O.toScheme}
    (sw : IsPullback d w e A.j) (C : AtlasAction B (w ≫ O.ι) ρ) : Nonempty (A.Transfer e d w C) := by
  have := A.iso
  have : IsSFT I.obj.π := I.objFT
  obtain ⟨fin,et,sur,l,hf,sl,L,⟨hl,hc⟩,hu⟩ := A.F.transport A.E.comm e sw C (on_base C)
  have sq := IsPullback.of_hasPullback (A.q e) A.T.u
  have := A.T.onto
  have := A.T.res.projective
  have := IsProjective.isProper A.T.u
  have hv : l ≫ A.q e = (w ≫ A.T.M.j) ≫ A.T.u := by rw [Category.assoc,A.T.res.comm]; exact sl.w
  let g := pullback.lift l (w ≫ A.T.M.j) hv
  have sg : IsPullback g w (A.f e) A.T.M.j := by
    apply IsPullback.of_right _ (pullback.lift_snd ..) sq
    rw [pullback.lift_fst,A.T.res.comm]; exact sl
  have n : Both A.F.H := A.F.H.source_cartesian
  have c : Both L := L.source_cartesian
  obtain ⟨i,⟨h,k⟩,_⟩ := Graph.iso sq hl A.arrows.carries
  refine ⟨⟨fin,et,?_,?_,?_,sq,sq.paste_horiz (IsPullback.of_hasPullback e A.m),?_,?_,
    A.T.llp.base_change sq.flip,l,hf,sl,g,pullback.lift_fst ..,sg,L,hl,hc,
    fun L' u t ↦ hu L' ⟨u,t⟩,n,c,n.square c hl,i,h,k⟩⟩
  · infer_instance
  · infer_instance
  · intro se; exact ⟨sur se,by infer_instance⟩
  · infer_instance
  · infer_instance
end Stage

#print axioms on_base
#print axioms Stage.transfer
end Positive.TheoremSix.Isolated.Etale50
