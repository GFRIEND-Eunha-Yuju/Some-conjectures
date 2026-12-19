import TestIsolated45
import WholeActionGroupoid
import SevenPaperExact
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

section Graph
variable {X Y : Scheme.{0}}

theorem over_id {p : Y ⟶ X} (hp : Birat p) : Scheme.BirationalOver p (𝟙 X) := by
  obtain ⟨Z,i,hi,hid,hj,hjd⟩ := hp
  let j := i ≫ p
  let u : Y.PartialIso X := ⟨i.opensRange, i.denseRange, j.opensRange, j.denseRange,
    i.isoOpensRange.symm ≪≫ j.isoOpensRange⟩
  refine ⟨u,?_⟩
  change (i.isoOpensRange.inv ≫ j.isoOpensRange.hom) ≫ j.opensRange.ι ≫ 𝟙 X = i.opensRange.ι ≫ p
  rw [Category.comp_id, Category.assoc, j.isoOpensRange_hom_ι]
  exact (Category.assoc _ i p).symm.trans (congrArg (· ≫ p) i.isoOpensRange_inv_comp)

/-- Pointwise finiteness of the *image*, not the size of the resolving fibres.
We take the scheme-theoretic graph image, then use finite birational rigidity. -/
theorem collapse {T X Y : SchFT ℂ} (p : T ⟶ X) (w : T ⟶ Y) [IsProper p.hom]
    [AlgebraicGeometry.IsReduced T.X] (hn : nnNormal X.X) (hp : Birat p.hom)
    (h : ∀ x : X.ratPt, (w.pt '' (p.pt ⁻¹' {x})).Finite) :
    ∃ a : X.X ⟶ Y.X, p.hom ≫ a = w.hom ∧ a ≫ Y.π = X.π := by
  let g : T.X ⟶ pullback X.π Y.π := pullback.lift p.hom w.hom (p.over.trans w.over.symm)
  let k := g.imageι ≫ pullback.fst X.π Y.π
  let l := g.imageι ≫ pullback.snd X.π Y.π
  have ek : g.toImage ≫ k = p.hom := by rw [← Category.assoc,g.toImage_imageι,pullback.lift_fst]
  have el : g.toImage ≫ l = w.hom := by rw [← Category.assoc,g.toImage_imageι,pullback.lift_snd]
  have ov : l ≫ Y.π = k ≫ X.π := by rw [Category.assoc,Category.assoc,pullback.condition]
  have : IsSFT k := by unfold k; constructor
  have : IsProper (g.toImage ≫ k) := by rw [ek]; infer_instance
  have := IsProper.of_comp g.toImage k
  have : Surjective g.toImage := by
    constructor
    intro y
    change y ∈ range g.toImage
    rw [← g.toImage.isClosedMap.isClosed_range.closure_eq]
    exact g.toImage.denseRange y
  have := UniversallyClosed.of_comp_surjective g.toImage k
  have : IsProper k := (isProper_iff k).mpr ⟨inferInstance,inferInstance,inferInstance⟩
  have : IsSFT (k ≫ X.π) := by constructor
  let G : SchFT ℂ := ⟨_,k ≫ X.π⟩
  let a : G ⟶ X := ⟨k,rfl⟩
  let b : G ⟶ Y := ⟨l,ov⟩
  let c : T ⟶ G := ⟨g.toImage,by rw [← Category.assoc,ek,p.over]⟩
  have ac : c ≫ a = p := SFT.Hom.ext ek
  have bc : c ≫ b = w := SFT.Hom.ext el
  have sc : Function.Surjective (c.pt : T.ratPt → G.ratPt) := fun x ↦
    (c.hom.mem_range_an c.over x).mpr (g.toImage.surjective _)
  have : IsProper a.hom := ‹IsProper k›
  have ha : IsFinite k := by
    apply Q478.TheoremSeven.finite_of_finite_composite a id
    intro x
    apply Set.Finite.of_finite_image (f := b.pt)
    · refine (h x).subset ?_
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨t,rfl⟩ := sc z
      exact ⟨t,by change p.pt t = x; rw [← ac,SFT.pt_comp]; exact hz,by rw [← bc,SFT.pt_comp]⟩
    · intro y hy z hz e
      apply Subtype.ext
      apply Scheme.pt.ext
      apply (cancel_mono g.imageι).mp
      apply pullback.hom_ext
      · rw [Category.assoc,Category.assoc]
        exact congrArg (fun t : X.ratPt ↦ t.val.hom) ((show a.pt y = x from hy).trans (show a.pt z = x from hz).symm)
      · rw [Category.assoc,Category.assoc]
        exact congrArg (fun t : Y.ratPt ↦ t.val.hom) e
  have := IsSchemeTheoreticallyDominant.isReduced g.toImage
  have hb : Birat k := by
    obtain ⟨Z,i,hi,hid,hj,hjd⟩ := hp
    exact Birat.of_dominant_section (i := i ≫ g.toImage) (j := i ≫ p.hom) (by rw [Category.assoc,ek])
  have := LocallyOfFiniteType.isLocallyNoetherian X.π
  have := Q478.TheoremSeven.iso_of_finite_birational_normal k hn (over_id hb)
  have h' : p.hom ≫ inv k ≫ l = w.hom := by rw [← ek,Category.assoc,IsIso.hom_inv_id_assoc,el]
  exact ⟨_,h',by rw [Category.assoc,ov,IsIso.inv_hom_id_assoc]⟩
end Graph
end Positive.TheoremSix.Isolated.Strict46
