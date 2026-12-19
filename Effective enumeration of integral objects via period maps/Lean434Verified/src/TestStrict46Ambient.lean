import TestStrict46Frames
import WholeCoprodAction
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.PathGeneration Positive.Resolved Positive.Whole
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Strict46
variable {B : Atlas (Sp ℂ)} {X Y T : Scheme.{0}}

/-- In addition to scheme-valued unit and cocycle, require the other
square to be cartesian. This does not assume groupoid laws on `B`. -/
def Both {q : X ⟶ B.U} {π : X ⟶ Sp ℂ} (C : AtlasAction B q π) : Prop :=
  IsPullback (pullback.fst B.t q) C.act B.s q

section Ambient
variable (I : ComplexAtlas B) {U : SchFT ℂ} (e : U ⟶ I.obj) [IsOpenImmersion e.hom]
    (sat : B.s ⁻¹' range e.hom = B.t ⁻¹' range e.hom)
local notation "R" => RestrictedAtlas.atlas I e sat
local notation "m" => RestrictedAtlas.map I e sat
variable {q : X ⟶ U.X} {π : X ⟶ Sp ℂ} (C : AtlasAction (RestrictedAtlas.atlas I e sat) q π)

theorem ambientSquare (a : X ⟶ U.X) :
    IsPullback (pullback.fst (R).t a ≫ m) (pullback.snd (R).t a) B.t (a ≫ e.hom) :=
  (IsPullback.of_hasPullback (R).t a).paste_horiz (RestrictedAtlas.target I e sat)

abbrev ambientMap : pullback B.t (q ≫ e.hom) ⟶ X := (ambientSquare I e sat q).isoPullback.inv ≫ C.act

theorem ambientCarries {r : T ⟶ B.R} {x y : T ⟶ X} :
    Carries (ambientMap I e sat C) r x y ↔ ∃ s : T ⟶ (R).R, s ≫ m = r ∧ Carries C.act s x y := by
  let H := ambientSquare I e sat q
  constructor
  · rintro ⟨w,rfl⟩
    let u := pullback.lift r x w ≫ H.isoPullback.inv
    have h : u ≫ pullback.snd (R).t q = x := by
      unfold u; rw [Category.assoc,H.isoPullback_inv_snd,pullback.lift_snd]
    refine ⟨u ≫ pullback.fst (R).t q,?_,⟨?_,?_⟩⟩
    · unfold u; rw [Category.assoc,Category.assoc,H.isoPullback_inv_fst,pullback.lift_fst]
    · rw [Category.assoc,pullback.condition,← Category.assoc,h]
    · refine Eq.trans ?_ (Category.assoc (pullback.lift r x w) H.isoPullback.inv C.act)
      apply congrArg (fun v ↦ v ≫ C.act)
      apply pullback.hom_ext
      · exact pullback.lift_fst ..
      · exact (pullback.lift_snd ..).trans h.symm
  · rintro ⟨s,rfl,w,rfl⟩
    refine ⟨by rw [Category.assoc,(RestrictedAtlas.target I e sat).w,← Category.assoc,w,Category.assoc],?_⟩
    unfold ambientMap
    rw [← Category.assoc]
    congr 1
    apply (cancel_mono H.isoPullback.hom).mp
    rw [Category.assoc,H.isoPullback.inv_hom_id,Category.comp_id]
    apply pullback.hom_ext
    · rw [pullback.lift_fst,Category.assoc,H.isoPullback_hom_fst,pullback.lift_fst_assoc]
    · rw [pullback.lift_snd,Category.assoc,H.isoPullback_hom_snd,pullback.lift_snd]

/-- Regard a scheme over a saturated open as a space for the whole atlas.
In particular, the cocycle is now quantified over *ambient* arrows. -/
def ambient : AtlasAction B (q ≫ e.hom) π where
  act := ambientMap I e sat C
  source := by
    unfold ambientMap
    rw [Category.assoc,← Category.assoc C.act,C.source,Category.assoc,RestrictedAtlas.source,
      ← Category.assoc (pullback.fst ..),← Category.assoc,(ambientSquare I e sat q).isoPullback_inv_fst]
  «over» := by
    unfold ambientMap
    rw [Category.assoc,C.over,← Category.assoc,(ambientSquare I e sat q).isoPullback_inv_snd]
  unit x := (ambientCarries I e sat C).mpr ⟨_,by
    rw [Category.assoc,Category.assoc,RestrictedAtlas.unit_map,Category.assoc],C.unit x⟩
  cocycle := by
    intro P r s x y z w h k
    obtain ⟨s',rfl,h'⟩ := (ambientCarries I e sat C).mp h
    obtain ⟨r',rfl,k'⟩ := (ambientCarries I e sat C).mp k
    have u : r' ≫ (R).t = s' ≫ (R).s := by
      rw [← cancel_mono e.hom,Category.assoc,← (RestrictedAtlas.target I e sat).w,
        Category.assoc s',RestrictedAtlas.source,← Category.assoc,← Category.assoc]; exact w
    exact (ambientCarries I e sat C).mpr ⟨_,RestrictedAtlas.join_map I e sat r' s' u,C.cocycle u h' k'⟩

theorem ambientBoth (h : Both C) : Both (ambient I e sat C) := by
  have H := ambientSquare I e sat q
  have K := IsPullback.paste_horiz h (RestrictedAtlas.source_isPullback I e sat)
  exact IsPullback.of_iso_pullback ⟨(ambient I e sat C).source.symm⟩
    (H.isoPullback.symm ≪≫ K.isoPullback)
    (by rw [Iso.trans_hom,Category.assoc,K.isoPullback_hom_fst,Iso.symm_hom,H.isoPullback_inv_fst])
    (by rw [Iso.trans_hom,Category.assoc,K.isoPullback_hom_snd]; rfl)

theorem ambientEquivariant {a : Y ⟶ U.X} {ρ : Y ⟶ Sp ℂ} (D : AtlasAction (RestrictedAtlas.atlas I e sat) a ρ)
    {f : X ⟶ Y} (h : C.Equivariant D f) :
    (ambient I e sat C).Equivariant (ambient I e sat D) f := by
  intro P r x y k
  obtain ⟨s,hs,h'⟩ := (ambientCarries I e sat C).mp k
  exact (ambientCarries I e sat D).mpr ⟨s,hs,h h'⟩
end Ambient

end Positive.TheoremSix.Isolated.Strict46
