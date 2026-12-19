import TestComponent52Fibre
import TestNormal52Smooth

/-! # From a sheet over the complex fibre of an arithmetic resolution to descent

The comparison on the complex fibre is constructed from the arithmetic one.
The action is only on the arithmetic refinement and its complex fibre. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue Q478.Cover
open Positive.TheoremSix.Isolated HypothesisCut
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.AtlasAction.ArithmeticStage
variable {S Z X V W : Scheme.{0}} {D : Atlas S} {K : IntermediateField ℚ ℂ}
  {a : Z ⟶ D.U} {z : Z ⟶ Sp K} [LocallyOfFiniteType z]
  [GroupoidLaws D] [AlgebraicGeometry.IsReduced Z] [NumberField K]
  [QuasiCompact D.t] [QuasiSeparated D.t] [LocallyOfFiniteType D.p] [IsAffineHom z]
  {b : Sp K ⟶ S} {A : AtlasAction D a z} {σ : K →+* ℂ}
  {u : X ⟶ Z} {π : X ⟶ Sp ℂ} [IsSFT π] {α : X ⟶ D.U} {C : AtlasAction D α π}
  {c : W ⟶ D.U} {ρ : W ⟶ Sp ℂ}

theorem certificate_of_fibre_sheet (L : ArithmeticStage A) (hn : nnNormal L.X)
    (e : z ≫ b = a ≫ D.p) (sz : IsPullback u π z (Sp.map σ))
    (hu : (C.compBase (Sp.map σ)).Equivariant A u)
    {P : Resolution.Model (z.smoothLocus.ι ≫ z)} {p : P.Y ⟶ Z} {m : L.X ⟶ P.Y}
    (hp : P.Resolves z.smoothLocus.ι z p) (hm : m ≫ p = L.p)
    (f : V ⟶ pullback p u) [IsFinite f] [Etale f] (d : W ⟶ V) [IsOpenImmersion d]
    (E : AtlasAction D c ρ) (hc : E.Equivariant C (d ≫ f ≫ pullback.snd p u))
    (ec : d ≫ f ≫ pullback.snd p u ≫ π = ρ) {H : W.Opens} (hH : E.Saturated H)
    {Y : SchFT ℂ} (g : H.toScheme ⟶ Y.X) [IsDominant g] (hi : E.Invariant H g)
    (eg : g ≫ Y.π = H.ι ≫ ρ) (target : OpenTarget Y) : HasAtlasCertificate D a z := by
  have sn := IsPullback.of_hasPullback L.p u
  have sc := sn.paste_vert sz
  obtain ⟨isoP,denseP,smP,qcP,_⟩ := resolution_fibre sz hp (IsPullback.of_hasPullback p u)
  have comm : (pullback.fst L.p u ≫ m) ≫ p = pullback.snd L.p u ≫ u := by
    rw [Category.assoc,hm,sn.w]
  let m' := pullback.lift (pullback.fst L.p u ≫ m) (pullback.snd L.p u) comm
  have hm' : m' ≫ pullback.snd p u = pullback.snd L.p u := pullback.lift_snd ..
  have := IsProjective.isProper L.p
  have normal := nnNormal_fieldExtension sc hn
  have hf : LocallyOfFiniteType (pullback.snd L.p u) := MorphismProperty.of_isPullback
    (P := @LocallyOfFiniteType) sn inferInstance
  have hq : QuasiCompact (pullback.snd L.p u) := MorphismProperty.of_isPullback
    (P := @QuasiCompact) sn inferInstance
  have eo := smoothLocus_field_pullback sz
  have he : pullback.fst L.p u ⁻¹ᵁ (L.p ⁻¹ᵁ z.smoothLocus) =
      pullback.snd L.p u ⁻¹ᵁ π.smoothLocus := by
    rw [← Scheme.Hom.comp_preimage,sn.w,Scheme.Hom.comp_preimage,eo]
  have iso := modification_isIso_baseChange sn L.iso
  rw [eo] at iso
  have hd := modification_dense_baseChange (O := L.p ⁻¹ᵁ z.smoothLocus) sc L.dense
  rw [he] at hd
  obtain ⟨B,⟨hv,hb⟩,_⟩ := Equivariant.existsUnique_baseChange_map L.eqv sz sn hu
  refine ProjectiveModel.certificate e L.p L.B L.eqv z.smoothLocus A.smooth_saturated
    z.dense_smoothLocus_of_perfectField L.iso sc hv ?_
  rw [he]
  exact Normal52.window_of_smooth normal hd hb denseP hm' f d E hc ec hH g hi eg target

#print axioms certificate_of_fibre_sheet
end Positive.Whole.AtlasAction.ArithmeticStage
end
