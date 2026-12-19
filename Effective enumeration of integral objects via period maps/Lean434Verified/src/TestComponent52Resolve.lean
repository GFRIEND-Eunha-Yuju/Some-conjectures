import TestComponent52
import TestNormal52Window

/-! # Arithmetic descent via an ordinary map to the old resolution

Neither normality nor reducedness is assumed on the stage. Its normalization
is performed over the ground field before extending to the chosen place.
No equivariance, dominance or field of definition is required for the map
to the old resolution. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue Q478.Cover
open Positive.TheoremSix.Isolated HypothesisCut
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6100000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.AtlasAction.ArithmeticStage
variable {S Z X R V W : Scheme.{0}} {D : Atlas S} {K : IntermediateField ℚ ℂ}
  {a : Z ⟶ D.U} {z : Z ⟶ Sp K} [LocallyOfFiniteType z]
  [GroupoidLaws D] [AlgebraicGeometry.IsReduced Z] [IsAffine Z]
  [NumberField K] [QuasiCompact D.t] [QuasiSeparated D.t] [LocallyOfFiniteType D.p]
  [IsAffineHom z] {b : Sp K ⟶ S} {A : AtlasAction D a z} {σ : K →+* ℂ}
  {u : X ⟶ Z} {π : X ⟶ Sp ℂ} [IsSFT π] {α : X ⟶ D.U} {C : AtlasAction D α π}
  {c : W ⟶ D.U} {ρ : W ⟶ Sp ℂ}

theorem certificate_of_resolution (M : ArithmeticStage A)
    (e : z ≫ b = a ≫ D.p) (sz : IsPullback u π z (Sp.map σ))
    (hu : (C.compBase (Sp.map σ)).Equivariant A u)
    {v : R ⟶ M.X} {r : R ⟶ X} (sn : IsPullback v r M.p u)
    {P : Resolution.Model (π.smoothLocus.ι ≫ π)} {p : P.Y ⟶ X} {m : R ⟶ P.Y}
    (hp : P.Resolves π.smoothLocus.ι π p) (hm : m ≫ p = r)
    (f : V ⟶ P.Y) [IsFinite f] [Etale f] (d : W ⟶ V) [IsOpenImmersion d]
    (w : W ⟶ π.smoothLocus.toScheme) (eq : d ≫ f = w ≫ P.j)
    (E : AtlasAction D c ρ) (hc : E.Equivariant C (w ≫ π.smoothLocus.ι))
    (ec : w ≫ π.smoothLocus.ι ≫ π = ρ) {H : W.Opens} (hH : E.Saturated H)
    {Y : SchFT ℂ} (g : H.toScheme ⟶ Y.X) [IsDominant g] (hi : E.Invariant H g)
    (eg : g ≫ Y.π = H.ι ≫ ρ) (target : OpenTarget Y) : HasAtlasCertificate D a z := by
  obtain ⟨L,q,hn,_,_,hq,_⟩ := M.normal_refinement
  have sq := (IsPullback.of_hasPullback q v).paste_vert sn
  rw [hq] at sq
  have sc := sq.paste_vert sz
  have := IsProjective.isProper L.p
  have normal := nnNormal_fieldExtension sc hn
  have hf : LocallyOfFiniteType (pullback.snd q v ≫ r) := MorphismProperty.of_isPullback
    (P := @LocallyOfFiniteType) sq inferInstance
  have hq' : QuasiCompact (pullback.snd q v ≫ r) := MorphismProperty.of_isPullback
    (P := @QuasiCompact) sq inferInstance
  have eo := smoothLocus_field_pullback sz
  have he : pullback.fst q v ⁻¹ᵁ (L.p ⁻¹ᵁ z.smoothLocus) =
      (pullback.snd q v ≫ r) ⁻¹ᵁ π.smoothLocus := by
    rw [← Scheme.Hom.comp_preimage,sq.w,Scheme.Hom.comp_preimage,eo]
  have iso := modification_isIso_baseChange sq L.iso
  rw [eo] at iso
  have hd := modification_dense_baseChange (O := L.p ⁻¹ᵁ z.smoothLocus) sc L.dense
  rw [he] at hd
  obtain ⟨B,⟨hv,hb⟩,_⟩ := Equivariant.existsUnique_baseChange_map L.eqv sz sq hu
  refine ProjectiveModel.certificate e L.p L.B L.eqv z.smoothLocus A.smooth_saturated
    z.dense_smoothLocus_of_perfectField L.iso sc hv ?_
  rw [he]
  have comm : (pullback.snd q v ≫ m) ≫ p = pullback.snd q v ≫ r := by rw [Category.assoc,hm]
  exact Normal52.window normal hd hb hp comm f d w eq E hc ec hH g hi eg target

#print axioms certificate_of_resolution
end Positive.Whole.AtlasAction.ArithmeticStage
end
