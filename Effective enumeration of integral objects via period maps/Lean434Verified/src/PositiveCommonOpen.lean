import PositiveNormCover
import PositiveActionRestrict
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
namespace Positive
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 3500
set_option backward.isDefEq.respectTransparency false

theorem common_open {S : Scheme.{0}} {D : Atlas S}
    {W N V B T C Y : SchFT ℂ} (p : N ⟶ W) (a : W.X ⟶ D.U) (U : W.X.Opens)
    (q : V ⟶ N) [IsFinite q.hom] [Etale q.hom]
    (i : B ⟶ V) [IsOpenImmersion i.hom]
    (hr : Set.range (i ≫ q ≫ p).hom ⊆ Set.range U.ι)
    (f : B ⟶ T) [Surjective f.hom]
    (ha : HasAction D ((i ≫ q ≫ p).hom ≫ a) f.hom)
    (v : C ⟶ T) [IsOpenImmersion v.hom]
    (w : C ⟶ Y) [IsOpenImmersion w.hom] [IsDominant w.hom]
    [Smooth Y.π] [IsIntegral Y.X] [IsProjective Y.π]
    (hd : 0 < topologicalKrullDim Y.X) (hb : Big (canonical Y.π)) :
    CoverOnNormal (D := D) W N p a U := by
  let l := pullback.fst f.hom v.hom
  let r := pullback.snd f.hom v.hom
  have hl : IsOpenImmersion l := by unfold l; infer_instance
  have hsur : Surjective r := by unfold r; infer_instance
  have hs : IsSFT (l ≫ B.π) := by
    have : IsSFT l := MorphismProperty.of_isPullback (P := @IsSFT)
      (IsPullback.of_hasPullback f.hom v.hom).flip (by infer_instance)
    infer_instance
  let X : SchFT ℂ := ⟨_, l ≫ B.π⟩
  let x : X ⟶ B := ⟨l,rfl⟩
  let y : X ⟶ C := ⟨r,by
    change r ≫ C.π = l ≫ B.π
    rw [← v.over,← Category.assoc,← f.over,← Category.assoc]
    unfold r l
    rw [pullback.condition]⟩
  obtain ⟨h,hf,hc⟩ := ha
  obtain ⟨h',hc',hf'⟩ := action_restrict (D := D)
    (IsPullback.of_hasPullback f.hom v.hom) _ h hc hf
  have hg : IsDominant (y ≫ w).hom := by
    change IsDominant (r ≫ w.hom)
    infer_instance
  refine ⟨X,V,Y,x ≫ i,q,y ≫ w,inferInstance,inferInstance,hg,?_,
    inferInstance,inferInstance,?_,inferInstance,hd,hb,?_⟩
  · change IsOpenImmersion (l ≫ i.hom)
    infer_instance
  · rw [Category.assoc]
    rintro _ ⟨z,rfl⟩
    exact hr ⟨l z,rfl⟩
  · rw [Category.assoc,SFT.comp_hom,Category.assoc]
    refine ⟨h',?_,hc'⟩
    change h' ≫ r ≫ w.hom = _ ≫ r ≫ w.hom
    exact (Category.assoc h' r w.hom).symm.trans ((congrArg (fun t => t ≫ w.hom) hf').trans (Category.assoc _ _ _))

#print axioms common_open
end
end Positive

