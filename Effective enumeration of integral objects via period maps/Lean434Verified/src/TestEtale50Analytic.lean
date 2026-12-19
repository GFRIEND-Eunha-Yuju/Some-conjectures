import TestEtale50Original
import AnalyticSpread
import PathAlgebraic

/-! # §6: one analytic cover, one RET model, all window actions

The input cover is topological on the old smooth variety. The action is
only prescribed on its topological restriction. Both projections of the
homeomorphism on the open are fixed, in particular the labels of the sheets
come from the same global Riemann existence comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.Resolved
open OAI.NumberTheory.Transcendence.Curves
open Positive.TransportAdapter Q478.Cover
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Etale50.Analytic
open Window
variable {X Y V : SchFT ℂ} {E : Type} [TopologicalSpace E]

abbrev Over (j : X ⟶ Y) (f : E → Y.ratPt) := {z : X.ratPt × E // j.pt z.1 = f z.2}

abbrev foot (j : X ⟶ Y) (f : E → Y.ratPt) (z : Over j f) := z.val.1

/-- Restriction commutes with a specified global identification of covers. -/
def restrict (j : X ⟶ Y) (f : E → Y.ratPt) (e : V ⟶ Y) (d : E ≃ₜ V.ratPt)
    (hd : ∀ z, e.pt (d z) = f z) : Over j e.pt ≃ₜ Over j f where
  toFun z := ⟨(z.val.1,d.symm z.val.2),z.property.trans (by rw [← hd,d.apply_symm_apply])⟩
  invFun z := ⟨(z.val.1,d z.val.2),z.property.trans (hd _).symm⟩
  left_inv z := Subtype.ext (Prod.ext rfl (d.apply_symm_apply _))
  right_inv z := Subtype.ext (Prod.ext rfl (d.symm_apply_apply _))
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (d.symm.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (d.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

variable {B : Atlas (Sp ℂ)} {I : ComplexAtlas B}

theorem conjugate {F : Type} [TopologicalSpace F] (I : ComplexAtlas B)
    {f : E → I.obj.ratPt} {g : F → I.obj.ratPt} (u : F ≃ₜ E) (hu : ∀ z, f (u z) = g z)
    {a : I.arr.ratPt → E → E} (L : I.Laws f a) :
    I.Laws g (fun r y ↦ u.symm (a r (u y))) := by
  refine ⟨?_,?_,?_,?_⟩
  · have h (z : {p : I.arr.ratPt × F // I.source p.1 = g p.2}) :
        I.source z.val.1 = f (u z.val.2) := z.property.trans (hu _).symm
    exact u.symm.continuous.comp (L.continuous.comp
      (((continuous_fst.comp continuous_subtype_val).prodMk
        (u.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk h))
  · intro r y h
    rw [← hu,u.apply_symm_apply,L.target _ _ (h.trans (hu _).symm)]
  · intro y
    rw [← hu,L.unit,u.symm_apply_apply]
  · intro z y hy
    rw [u.apply_symm_apply,L.comp z (u y) (hy.trans (hu _).symm)]

variable [GroupoidLaws B] {O : B.U.Opens} {p : Y.X ⟶ B.U}
    (A : Stage I O p) (hb : I.base = B.p)
local notation "K" => complex A.E.input.unit_sat hb

/-- The chosen algebraic model over the *old* smooth resolution, together
with its actual restriction to the good open. No action occurs here. -/
structure Model (j : (K).obj ⟶ Y) (f : E → Y.ratPt) where
  V : SchFT ℂ
  e : V ⟶ Y
  fin : IsFinite e.hom
  et : Etale e.hom
  onto : Function.Surjective f → Surjective e.hom
  d : E ≃ₜ V.ratPt
  comm : ∀ z, e.pt (d z) = f z
  i : sheets I (pullback.snd e.hom A.j) ⟶ V
  fst : i.hom = pullback.fst e.hom A.j
  u : (sheets I (pullback.snd e.hom A.j)).ratPt ≃ₜ Over j f
  base : ∀ z, foot j f (u z) = (projection A.E.input.unit_sat hb (pullback.snd e.hom A.j)).pt z
  sheet : ∀ z, d (u z).val.2 = i.pt z

theorem algebraize [Smooth Y.π] (j : (K).obj ⟶ Y) (hj : j.hom = A.j)
    (f : E → Y.ratPt) (hf : FinCovering f) : Nonempty (Model A hb j f) := by
  obtain ⟨V,e,d,fin,et,hd⟩ := LocalSystem.smooth_finite_covering (O := Y) f hf
  let w := pullback.snd e.hom A.j
  let r := projection A.E.input.unit_sat hb w
  let i : sheets I w ⟶ V := ⟨pullback.fst e.hom A.j,by
    change pullback.fst e.hom A.j ≫ V.π = w ≫ (K).obj.π
    rw [← e.over,← j.over,hj,pullback.condition_assoc]⟩
  have sq : IsPullback r.hom i.hom j.hom e.hom := by
    rw [hj]; exact (IsPullback.of_hasPullback e.hom A.j).flip
  obtain ⟨b,hb'⟩ := analyticPullback j e r i sq
  let u := b.trans (restrict j f e d hd)
  refine ⟨⟨V,e,fin,et,?_,d,hd,i,rfl,u,fun z ↦ (hb' z).1,?_⟩⟩
  · intro h
    apply resolve_surjective e (s := Sp.pt (RingHom.id ℂ))
    intro y
    obtain ⟨z,rfl⟩ := h y
    exact ⟨d z,hd z⟩
  · intro z
    exact (d.apply_symm_apply _).trans (hb' z).2

attribute [local instance] Model.fin Model.et

/-- After choosing the RET model once, any continuous action on the given
analytic restriction extends, with uniqueness among all over-arrow maps. -/
theorem use_model (U : Window.Universal A hb) {j : (K).obj ⟶ Y} {f : E → Y.ratPt}
    (M : Model A hb j f) {a : (K).arr.ratPt → Over j f → Over j f} (L : (K).Laws (foot j f) a) :
    let w := pullback.snd M.e.hom A.j
    let H := conjugate K M.u M.base L
    ∃ (C : AtlasAction B (w ≫ O.ι) (w ≫ O.ι ≫ I.obj.π))
      (T : A.Transfer M.e.hom (pullback.fst M.e.hom A.j) w C),
      Realizes A M.e.hom hb H T.arrow.hom ∧
      (∀ i, Realizes A M.e.hom hb H i → i = T.arrow.hom) ∧
      (Function.Surjective f → Surjective (A.q M.e.hom) ∧ Surjective (A.f M.e.hom)) := by
  obtain ⟨C,T,h,t⟩ := U M.e.hom (conjugate K M.u M.base L)
  exact ⟨C,T,h,t,fun h ↦ T.onto (M.onto h)⟩

#print axioms conjugate
#print axioms algebraize
#print axioms use_model
end Positive.TheoremSix.Isolated.Etale50.Analytic
