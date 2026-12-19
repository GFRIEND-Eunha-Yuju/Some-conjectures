import TestComponent52Window

/-! # What the absence of an equivariant sheet forces

The obstruction descends to an ordinary extension problem on a smooth
scheme, with no reference to period maps, Galois descent or the atlas. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry Q478.Res Q478.Res.Glue Q478.Cover
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.Whole.Seven44
open Positive.TheoremSix.Isolated HypothesisCut
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Component52
open Normal46 AtlasAction.ArithmeticStage
variable {S : Scheme.{0}} {D : Atlas S} {b : Sp ℂ ⟶ S}
  {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}

theorem obstruction_forces_failure [GroupoidLaws D] [IsAffine R.U]
    (P : RelativeScalarAtlas D b J) (hn : nnNormal J.reduced.obj.X)
    (hd : topologicalKrullDim R.U ≤ 2) (hp : SevenPeriod J) (h : SheetObstruction D J P.u) :
    ∃ (Y : Scheme.{0}) (ρ : Y ⟶ Sp ℂ) (T O A : SchFT ℂ) (g : T ⟶ O) (τ : A ⟶ O)
      (j : T.X ⟶ Y) (wj : j ≫ ρ = T.π), IsSFT ρ ∧ Smooth ρ ∧
      IsAffine T.X ∧ Smooth T.π ∧ IsAffine O.X ∧ Smooth O.π ∧
      IsOpenImmersion j ∧ IsDominant j ∧ IsFinite g.hom ∧ Etale g.hom ∧ Surjective g.hom ∧
      IsFinite τ.hom ∧ Etale τ.hom ∧ Surjective τ.hom ∧ OpenTarget A ∧ Returns g τ j wj ∧
      ¬ HasExtension g τ j := by
  obtain ⟨X,π,hft,hred,l,hcl,hπ,c,hc,C,hx,_,_,M,p,proj,_,iso,_,sm,qc,bad⟩ := h
  let i := l ≫ AtlasReduction.ι R.U
  have : IsAffine X := isAffine_of_isAffineHom i
  have wi : i ≫ J.base = π := by unfold i; rw [Category.assoc]; exact hπ
  have wc : i ≫ P.u = c := by unfold i; rw [Category.assoc]; exact hc
  have e : π ≫ b = c ≫ D.p := by rw [← wi,← wc,Category.assoc i J.base b,P.base.w,Category.assoc i P.u D.p]
  have : IsClosedImmersion (pullback.lift π c e) := by
    have h : pullback.lift π c e = i ≫ P.base.isoPullback.hom := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst,Category.assoc,P.base.isoPullback_hom_fst,wi]
      · rw [pullback.lift_snd,Category.assoc,P.base.isoPullback_hom_snd,wc]
    rw [h]; infer_instance
  have pos : 0 < topologicalKrullDim X := by rw [hx]; norm_num
  obtain ⟨U,hU,T,O,A,g,τ,j,wj,aT,sT,aO,sO,op,dj,fg,eg,sg,ft,et,st,tgt,ret,extend⟩ :=
    extension_problem e P C pos hx.le (isolated J hn hd).2 hp p
  have := IsProjective.isProper p
  have : IsSeparated (U.ι ≫ p ≫ π) := by infer_instance
  have : IsSFT (U.ι ≫ p ≫ π) := {}
  exact ⟨_,_,T,O,A,g,τ,j,wj,inferInstance,inferInstance,aT,sT,aO,sO,op,dj,fg,eg,sg,ft,et,st,
    tgt,ret,fun h ↦ bad (extend h)⟩

#print axioms obstruction_forces_failure
end Positive.Whole.Component52
end
