import TestNormal51Sheet
import WholeOpenImage

/-! # A window on the whole projective comparison from a single sheet

Only the old cover must exist on the whole resolution.  Equivariance and
the dominant map are read off an open in it, with no density condition. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue Q478.Cover
open HypothesisCut AtlasAction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.TheoremSix.Isolated.Normal51.Direct
variable {S X V W : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ Sp ℂ}
  {A : AtlasAction D a π} {O : X.Opens} {P : Resolution.Model (O.ι ≫ π)} {p : P.Y ⟶ X}
  (F : Direct A O p P.j) {c : W ⟶ D.U} {ρ : W ⟶ Sp ℂ}

theorem window [GroupoidLaws D] [IsSFT π] (e : V ⟶ P.Y) [IsFinite e] [Etale e]
    (d : W ⟶ V) [IsOpenImmersion d] (w : W ⟶ O.toScheme) (eq : d ≫ e = w ≫ P.j)
    (C : AtlasAction D c ρ) (hc : C.Equivariant A (w ≫ O.ι)) (ec : w ≫ O.ι ≫ π = ρ)
    {H : W.Opens} (hH : C.Saturated H) {Z : SchFT ℂ} (g : H.toScheme ⟶ Z.X) [IsDominant g]
    (hi : C.Invariant H g) (eg : g ≫ Z.π = H.ι ≫ ρ) (target : OpenTarget Z) :
    ComplexWindow F.H (F.q ⁻¹ᵁ O) := by
  obtain ⟨V',q,hf,het,hs,B,he,l,hl,cl,el⟩ := F.extend_sheet e d w eq C hc
  have hq : l ≫ q ≫ F.q = w ≫ O.ι := by
    rw [← Category.assoc,el,Category.assoc,F.cart.w,Category.id_comp]
  have hπ : l ≫ q ≫ F.q ≫ π = ρ := by
    simpa only [Category.assoc,ec] using congrArg (· ≫ π) hq
  obtain ⟨hl',hd',hi',eg'⟩ := cl.open_image hπ hH hi eg
  let L := l ''ᵁ H
  have hle : L ≤ q ⁻¹ᵁ (F.q ⁻¹ᵁ O) := by
    rintro _ ⟨x,_,rfl⟩
    change (l ≫ q ≫ F.q) x ∈ O
    rw [hq]; exact (w x).property
  let f := openImageMap l H g
  obtain ⟨Y,sm,hY,pr,hd,hb,U,j,hj,ej⟩ := target
  have := isDominant_restrictTarget L f U
  let r := restrictTarget L f U
  have hdom : IsDominant (r ≫ j) := by unfold r; infer_instance
  obtain ⟨u⟩ := (r ≫ j).denseRange.nonempty
  refine ⟨V',q,hf,het,hs,B,he,targetOpen L f U,⟨u.val,u.property⟩,
    B.saturated_targetOpen L hl' f hi' U,(targetOpen_le L f U).trans hle,
    Y,sm,pr,hY,hd,hb,r ≫ j,hdom,?_,?_⟩
  · intro T t x y z
    have eq' := B.invariant_restrictTarget L f hi' U z
    simpa only [r,Category.assoc] using congrArg (· ≫ j) eq'
  · simp only [r,Category.assoc,ej,restrictTarget_ι_assoc,f,L,eg',Scheme.homOfLE_ι_assoc]
end Positive.TheoremSix.Isolated.Normal51.Direct
