import ActiveWindow
import PositiveRETEquiv

/-! # Detecting the two cartesian squares on complex points

This is the full-faithfulness step for the restriction of an atlas cover to
a coarse window. No global morphism from the normalization to the window
is required. The algebraic comparison morphism is constructed from its
continuous counterpart.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open OAI.NumberTheory.Vojta.Geometry Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S} {W N : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U}
    {U : W.X.Opens} {O A T V B : SchFT ℂ} {G : Type} [Group G] {o : O.ratPt}
    {σ : FundamentalGroup O.ratPt o →* G}

/-- The explicit homeomorphism also records its projection to the base. -/
theorem analyticPullback (u : T ⟶ N) (q : V ⟶ N) (r : B ⟶ T) (i : B ⟶ V)
    (sq : IsPullback r.hom i.hom u.hom q.hom) :
    ∃ e : B.ratPt ≃ₜ {z : T.ratPt × V.ratPt // u.pt z.1 = q.pt z.2},
      ∀ x, (e x).val.1 = r.pt x ∧ (e x).val.2 = i.pt x := by
  let F := {z : T.ratPt × V.ratPt // u.pt z.1 = q.pt z.2}
  have hover : r ≫ u = i ≫ q := SFT.Hom.ext sq.w
  let j : B.ratPt → F := fun x => ⟨(r.pt x,i.pt x),by
    change u.pt (r.pt x) = q.pt (i.pt x)
    rw [← SFT.pt_comp,← SFT.pt_comp,hover]⟩
  have lift (z : F) : ∃ x : B.ratPt, r.pt x = z.val.1 ∧ i.pt x = z.val.2 :=
    ⟨⟨sq.ptLift z.val.1.val z.val.2.val (congrArg Subtype.val z.property),
      by erw [← r.over,Scheme.pt.pt_comp,IsPullback.ptLift_fst,z.val.1.property]⟩,
      Subtype.ext (sq.ptLift_fst _ _ (congrArg Subtype.val z.property)),
      Subtype.ext (sq.ptLift_snd _ _ (congrArg Subtype.val z.property))⟩
  choose k hk hl using lift
  have inj : Function.Injective j := by
    intro x y e
    apply Subtype.ext
    apply sq.isEmbedding_pt.injective
    exact Prod.ext (congrArg (fun z : F => z.val.1.val) e)
      (congrArg (fun z : F => z.val.2.val) e)
  have ri : Function.RightInverse k j := fun z => Subtype.ext (Prod.ext (hk z) (hl z))
  have li : Function.LeftInverse k j := fun x => inj (ri (j x))
  have hj : Continuous j := ((r.continuous_pt _).prodMk (i.continuous_pt _)).subtype_mk _
  have hkc : Continuous k := by
    apply continuous_induced_rng.mpr
    apply sq.isEmbedding_pt.isInducing.continuous_iff.mpr
    change Continuous (fun z : F => ((r.pt (k z)).val,(i.pt (k z)).val))
    simp only [hk,hl]
    exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  exact ⟨⟨⟨j,k,li,ri⟩,hj,hkc⟩,fun _ => ⟨rfl,rfl⟩⟩

/-- Recover the cartesian squares over the open from an analytic comparison. -/
theorem Spreads.of_analytic (u : T ⟶ N) (g : T ⟶ O) (q : V ⟶ N) (π : A ⟶ O)
    [IsFinite q.hom] [Etale q.hom] [IsFinite π.hom] [Etale π.hom]
    (e : {z : T.ratPt × V.ratPt // u.pt z.1 = q.pt z.2} ≃ₜ
         {z : T.ratPt × A.ratPt // g.pt z.1 = π.pt z.2})
    (he : ∀ z, (e z).val.1 = z.val.1) : Spreads u g π := by
  let X : SchFT ℂ := ⟨pullback u.hom q.hom,pullback.fst _ _ ≫ T.π⟩
  let r : X ⟶ T := ⟨pullback.fst _ _,rfl⟩
  let i : X ⟶ V := ⟨pullback.snd u.hom q.hom,by
    change pullback.snd u.hom q.hom ≫ V.π = pullback.fst _ _ ≫ T.π
    rw [← q.over,← u.over,pullback.condition_assoc]⟩
  let Y : SchFT ℂ := ⟨pullback g.hom π.hom,pullback.fst _ _ ≫ T.π⟩
  let s : Y ⟶ T := ⟨pullback.fst _ _,rfl⟩
  let f : Y ⟶ A := ⟨pullback.snd g.hom π.hom,by
    change pullback.snd g.hom π.hom ≫ A.π = pullback.fst _ _ ≫ T.π
    rw [← π.over,← g.over,pullback.condition_assoc]⟩
  have hx : IsPullback r.hom i.hom u.hom q.hom := IsPullback.of_hasPullback _ _
  have hy : IsPullback s.hom f.hom g.hom π.hom := IsPullback.of_hasPullback _ _
  have er : Etale r.hom := MorphismProperty.of_isPullback (P := @Etale) hx.flip inferInstance
  have es : Etale s.hom := MorphismProperty.of_isPullback (P := @Etale) hy.flip inferInstance
  obtain ⟨l,hl⟩ := analyticPullback u q r i hx
  obtain ⟨k,hk⟩ := analyticPullback g π s f hy
  let d := (l.trans e).trans k.symm
  have h (x : X.ratPt) : r.pt x = s.pt (d x) := by
    rw [← (hl x).1, ← (hk (d x)).1]
    change _ = (k (k.symm (e (l x)))).val.1
    rw [k.apply_symm_apply,he]
  obtain ⟨b,⟨hb,_⟩,_⟩ := ret_equiv r s d h
  let a : X.X ≅ Y.X := ⟨b.hom.hom,b.inv.hom,
    congrArg (fun t : X ⟶ X => t.hom) b.hom_inv_id,
    congrArg (fun t : Y ⟶ Y => t.hom) b.inv_hom_id⟩
  have hf : a.hom ≫ s.hom = r.hom := congrArg (fun t : X ⟶ T => t.hom) hb
  refine ⟨V,X,q,i,r,b.hom ≫ f,inferInstance,inferInstance,hx.flip,?_⟩
  refine IsPullback.of_iso_pullback ⟨?_⟩ a hf rfl
  change r.hom ≫ g.hom = (a.hom ≫ f.hom) ≫ π.hom
  rw [← hf,Category.assoc,hy.w,Category.assoc]

#print axioms analyticPullback
#print axioms Spreads.of_analytic
end
end Positive.Active
