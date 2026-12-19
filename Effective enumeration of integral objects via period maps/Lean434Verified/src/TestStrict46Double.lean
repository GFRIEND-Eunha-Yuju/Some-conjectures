import TestStrict46Iso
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
variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : I.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    {A : Part I J f hp} (E : A.Arrows)
open Whole
variable {Y : SchFT ℂ} {q : Y ⟶ model A.N.π}
  (e : pullback (source E) q ≅ pullback (target E) q)
  (he : e.hom ≫ pullback.fst (target E) q = pullback.fst (source E) q)
  (b : pullback B.t (q.hom ≫ A.q) ⟶ Y.X)
  (C : AtlasAction B A.q A.N.π) (D : AtlasAction B (q.hom ≫ A.q) Y.π)

abbrev leftFrame (q : Y ⟶ model A.N.π) := up E.left.symm (SFT.pullback_hom (source E) q)

include C in
theorem left_birat [Etale q.hom] : Birat (leftFrame E q) := by
  have h : Birat (leftComparison E) := by
    rw [left_eq E C]
    obtain ⟨Z,i,hi,di,hj,dj⟩ := comparison_birat E
    refine ⟨Z,i,hi,di,?_,?_⟩ <;> rw [← Category.assoc i] <;> infer_instance
  have : Etale (down B.s A.q q.hom) := MorphismProperty.of_isPullback (P := @Etale)
    (down_square B.s A.q q.hom).flip inferInstance
  have : Etale (pullback.fst (source E) q).hom := MorphismProperty.of_isPullback (P := @Etale)
    (SFT.pullback_hom (source E) q).flip inferInstance
  exact birat_change (up_square E.left.symm (SFT.pullback_hom (source E) q)) h
    (down B.s A.q q.hom).isOpenMap (pullback.fst (source E) q).hom.isOpenMap

abbrev coverMap := pullback.lift (pullback.fst B.t (q.hom ≫ A.q)) D.act D.source.symm

theorem cover_square (eq : D.Equivariant C q.hom) :
    coverMap D ≫ down B.s A.q q.hom = down B.t A.q q.hom ≫ (modificationIso C).hom := by
  change _ = down B.t A.q q.hom ≫ forward C
  apply pullback.hom_ext
  · simp only [coverMap,forward,down,Category.assoc,pullback.lift_fst]
  · rw [Category.assoc,pullback.lift_snd,pullback.lift_snd_assoc,Category.assoc,pullback.lift_snd]
    exact (eq D.universal_carries).choose_spec.symm

include he in
theorem recovered (hb : (toFrame E q).hom ≫ D.act = (e.inv ≫ pullback.snd (source E) q).hom) :
    e.hom.hom ≫ (toFrame E q).hom ≫ coverMap D = leftFrame E q := by
  apply pullback.hom_ext
  · rw [Category.assoc e.hom.hom,Category.assoc (toFrame E q).hom,pullback.lift_fst]
    change e.hom.hom ≫ up E.right.symm (SFT.pullback_hom (target E) q) ≫ _ = _
    rw [pullback.lift_fst,pullback.lift_fst,← Category.assoc e.hom.hom,← SFT.comp_hom,he]
  · rw [Category.assoc e.hom.hom,Category.assoc (toFrame E q).hom,pullback.lift_snd,hb,
      ← SFT.comp_hom,Iso.hom_inv_id_assoc,pullback.lift_snd]

include he in
/-- An actual isomorphism of the two pullbacks of the same cover. Its
inverse is checked on the original resolution. No groupoid axioms needed. -/
theorem cover_iso [Etale q.hom] [IsFinite q.hom] (eq : D.Equivariant C q.hom)
    (hb : (toFrame E q).hom ≫ D.act = (e.inv ≫ pullback.snd (source E) q).hom) :
    IsIso (coverMap D) := by
  have : IsFinite (down B.t A.q q.hom) := MorphismProperty.of_isPullback (P := @IsFinite)
    (down_square B.t A.q q.hom).flip inferInstance
  have : IsFinite (down B.s A.q q.hom) := MorphismProperty.of_isPullback (P := @IsFinite)
    (down_square B.s A.q q.hom).flip inferInstance
  have : IsFinite (coverMap D ≫ down B.s A.q q.hom) := by rw [cover_square C D eq]; infer_instance
  have := IsFinite.of_comp (coverMap D) (down B.s A.q q.hom)
  have : Smooth (model A.N.π).π := inferInstanceAs (Smooth A.N.π)
  have : Smooth Y.π := by rw [← q.over]; infer_instance
  let s := pullback.snd B.s (q.hom ≫ A.q) ≫ Y.π
  have := Smooth.isReduced (pullback.snd B.t (q.hom ≫ A.q) ≫ Y.π)
  have := LocallyOfFiniteType.isLocallyNoetherian s
  have hn : nnNormal (pullback B.s (q.hom ≫ A.q)) := fun x ↦
    ⟨(s.smoothAt x).isDomain, normal_of_smooth s x⟩
  apply Q478.TheoremSeven.iso_of_finite_birational_normal _ hn
  apply over_id
  have : IsIso e.hom.hom := by
    refine ⟨e.inv.hom,?_,?_⟩ <;> rw [← SFT.comp_hom] <;> simp
  have := comparison_dom E
  have : IsDominant (toFrame E q).hom := up_dom E.right.symm (SFT.pullback_hom (target E) q)
  obtain ⟨Z,i,hi,di,hj,dj⟩ := left_birat E (q := q) C
  exact Birat.of_dominant_section (i := i ≫ e.hom.hom ≫ (toFrame E q).hom) (j := i ≫ leftFrame E q)
    (by rw [Category.assoc i,Category.assoc e.hom.hom,recovered E e he D hb])
end Positive.TheoremSix.Isolated.Strict46
