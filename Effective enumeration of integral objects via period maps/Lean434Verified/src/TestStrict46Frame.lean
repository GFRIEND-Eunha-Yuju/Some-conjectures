import TestStrict46Base
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.PathGeneration Positive.Resolved
open Q478.Res Q478.Res.Glue
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Strict46
open Frame44
open Part.Arrows
local notation "s₀" => Sp.pt (RingHom.id ℂ)

section Change
variable {U N Y R T V : Scheme.{0}} (m : R ⟶ U) (a : N ⟶ U) (q : Y ⟶ N)

abbrev down := pullback.lift (pullback.fst m (q ≫ a)) (pullback.snd m (q ≫ a) ≫ q)
  (show _ ≫ m = _ ≫ a by rw [Category.assoc,pullback.condition])

theorem down_square : IsPullback (down m a q) (pullback.snd m (q ≫ a)) (pullback.snd m a) q := by
  apply IsPullback.of_right _ (pullback.lift_snd ..) (IsPullback.of_hasPullback m a)
  rw [pullback.lift_fst]
  exact IsPullback.of_hasPullback ..

variable {m a q} {d : T ⟶ R} {k : T ⟶ N} (h : d ≫ m = k ≫ a)
  {r : V ⟶ T} {l : V ⟶ Y} (sq : IsPullback r l k q)

abbrev up := pullback.lift (r ≫ d) l (show _ ≫ m = _ ≫ q ≫ a by
  rw [Category.assoc,h,← Category.assoc r,sq.w,Category.assoc])

theorem up_square : IsPullback r (up h sq) (pullback.lift d k h) (down m a q) := by
  have w : r ≫ pullback.lift d k h = up h sq ≫ down m a q := by
    apply pullback.hom_ext
    · simp only [up,down,Category.assoc,pullback.lift_fst]
    · simp only [up,down,Category.assoc,pullback.lift_snd,pullback.lift_snd_assoc,sq.w]
  apply IsPullback.of_bot _ w (down_square m a q)
  rw [pullback.lift_snd,pullback.lift_snd]
  exact sq

theorem up_dom [Etale q] [IsDominant (pullback.lift d k h)] : IsDominant (up h sq) := by
  have : Etale (down m a q) := MorphismProperty.of_isPullback (P := @Etale)
    (down_square m a q).flip inferInstance
  exact isDominant_fst_of_isPullback_open (up_square h sq).flip (down m a q).isOpenMap
end Change

section Inverse
variable {X Y T : SchFT ℂ} {s t : T ⟶ X} {q : Y ⟶ X}
  (e : pullback s q ≅ pullback t q) (he : e.hom ≫ pullback.fst t q = pullback.fst s q)

include he in
theorem inv_fst : e.inv ≫ pullback.fst s q = pullback.fst t q := by
  rw [← he, Iso.inv_hom_id_assoc]

include he in
theorem inv_run {W : Scheme.{0}} (r : W ⟶ T.X) (y : W ⟶ Y.X) (hy : y ≫ q.hom = r ≫ s.hom) :
    run e.symm r (run e r y hy) (run_target e he r y hy) = y := by
  let i := (SFT.pullback_hom s q).lift r y hy.symm
  have hi : i ≫ e.hom.hom ≫ (pullback.fst t q).hom = r := by
    rw [← SFT.comp_hom,he]; exact IsPullback.lift_fst ..
  have h : (SFT.pullback_hom t q).lift r (run e r y hy) (run_target e he r y hy).symm = i ≫ e.hom.hom := by
    apply (SFT.pullback_hom t q).hom_ext
    · rw [IsPullback.lift_fst,Category.assoc,hi]
    · rw [IsPullback.lift_snd,Category.assoc]; rfl
  rw [run,h,Category.assoc,← SFT.comp_hom,← SFT.comp_hom]
  rw [show e.hom ≫ e.symm.hom ≫ _ = pullback.snd s q from e.hom_inv_id_assoc _]
  exact IsPullback.lift_snd ..
end Inverse

variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : I.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    {A : Part I J f hp} (E : A.Arrows)
variable {Y : SchFT ℂ} (q : Y ⟶ model A.N.π)

abbrev frameChart : SchFT ℂ := by
  have : IsSFT B.t := by
    have : IsSFT I.obj.π := I.objFT
    have : IsSFT (B.t ≫ I.obj.π) := by change IsSFT (B.t ≫ I.base); rw [← I.compat]; exact I.arrFT
    exact IsSFT.of_comp B.t I.obj.π
  have : IsSFT (pullback.snd B.t (q.hom ≫ A.q) ≫ Y.π) := by constructor
  exact ⟨_,pullback.snd B.t (q.hom ≫ A.q) ≫ Y.π⟩

abbrev baseChange : frameChart q ⟶ chartObj A :=
  ⟨down B.t A.q q.hom,by
    change down B.t A.q q.hom ≫ pullback.snd B.t A.q ≫ (model A.N.π).π = _
    rw [pullback.lift_snd_assoc,Category.assoc,q.over]⟩

abbrev toFrame : pullback (target E) q ⟶ frameChart q :=
  ⟨up E.right.symm (SFT.pullback_hom (target E) q),by
    change _ ≫ pullback.snd B.t (q.hom ≫ A.q) ≫ Y.π = _
    rw [pullback.lift_snd_assoc,(pullback.snd (target E) q).over]⟩

theorem frame_square : IsPullback (pullback.fst (target E) q).hom (toFrame E q).hom
    (toChart E).hom (baseChange q).hom := up_square E.right.symm (SFT.pullback_hom (target E) q)

variable {q} (e : pullback (source E) q ≅ pullback (target E) q)
    (he : e.hom ≫ pullback.fst (target E) q = pullback.fst (source E) q)

include he in
/-- Extension on the *whole* double pullback of the cover. No point of the
exceptional fibre is removed, and no finite-fibre assumption on `A.q` is used. -/
theorem frame_map [Etale q.hom] [IsFinite q.hom] (a : pullback B.t A.q ⟶ A.N.Y)
    (ha : comparison E ≫ a = E.u) (oa : a ≫ A.N.π = (chartObj A).π) :
    ∃ b : pullback B.t (q.hom ≫ A.q) ⟶ Y.X,
      (toFrame E q).hom ≫ b = (e.inv ≫ pullback.snd (source E) q).hom ∧
      b ≫ Y.π = (frameChart q).π ∧ b ≫ q.hom = (baseChange q).hom ≫ a := by
  let w := e.inv ≫ pullback.snd (source E) q
  let l : chartObj A ⟶ model A.N.π := ⟨a,oa⟩
  have h : w ≫ q = toFrame E q ≫ baseChange q ≫ l := by
    have u : toFrame E q ≫ baseChange q = pullback.fst (target E) q ≫ toChart E :=
      SFT.Hom.ext (frame_square E q).w.symm
    have v : toChart E ≫ l = source E := SFT.Hom.ext ha
    rw [← Category.assoc (toFrame E q),u,Category.assoc (pullback.fst (target E) q),v]
    unfold w
    rw [Category.assoc,← pullback.condition,← Category.assoc e.inv,inv_fst e he]
  have et : Etale (baseChange q).hom := MorphismProperty.of_isPullback (P := @Etale)
    (down_square B.t A.q q.hom).flip inferInstance
  have ef : Etale (pullback.fst (target E) q).hom := MorphismProperty.of_isPullback (P := @Etale)
    (SFT.pullback_hom (target E) q).flip inferInstance
  have : IsProper (toFrame E q).hom := MorphismProperty.of_isPullback (P := @IsProper)
    (frame_square E q) (comparison_proper E)
  have : Smooth (model E.T.π).π := inferInstanceAs (Smooth E.T.π)
  have : Smooth (pullback (target E) q).π := by rw [← (pullback.fst (target E) q).over]; infer_instance
  have := Smooth.isReduced (pullback (target E) q).π
  have : Smooth (chartObj A).π := inferInstanceAs (Smooth (pullback.snd B.t A.q ≫ A.N.π))
  have : Smooth (frameChart q).π := by rw [← (baseChange q).over]; infer_instance
  have hn : nnNormal (frameChart q).X := fun x ↦ ⟨((frameChart q).π.smoothAt x).isDomain,
    normal_of_smooth (frameChart q).π x⟩
  have hb := birat_change (frame_square E q) (comparison_birat E)
    (baseChange q).hom.isOpenMap (pullback.fst (target E) q).hom.isOpenMap
  obtain ⟨b,hb,ob⟩ := collapse (toFrame E q) w hn hb (by
    intro x
    refine (Set.finite_coe_iff.mp (q.finite_pointsFiber ((baseChange q ≫ l).pt x))).subset ?_
    rintro _ ⟨z,hz,rfl⟩
    change q.pt (w.pt z) = _
    rw [← SFT.pt_comp,h,SFT.pt_comp,show (toFrame E q).pt z = x from hz])
  have := Smooth.isReduced (frameChart q).π
  have : IsDominant (toChart E).hom := comparison_dom E
  have := isDominant_fst_of_isPullback_open (frame_square E q).flip (baseChange q).hom.isOpenMap
  refine ⟨b,hb,ob,?_⟩
  change b ≫ q.hom = (baseChange q ≫ l).hom
  apply ext_of_isDominant_of_isSeparated (model A.N.π).π _ (toFrame E q).hom
  · rw [← Category.assoc (toFrame E q).hom,hb]; exact congrArg SFT.Hom.hom h
  · rw [Category.assoc,q.over,ob,(baseChange q ≫ l).over]
end Positive.TheoremSix.Isolated.Strict46
