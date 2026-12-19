import TestNormal52Sheet
import WholeOpenImage

/-! # A window on the given modification, not on a new comparison

The arrow data reside on `X`, `M` and the open sheet `W`. Only the ordinary
scheme map `m : M ⟶ P.Y` is needed on the side of the resolution. -/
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
namespace Positive.TheoremSix.Isolated.Normal52
open Strict46
variable {S X M Y V W : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : X ⟶ D.U} {π : X ⟶ Sp ℂ} {A : AtlasAction D a π}
  {O : X.Opens} {r : M ⟶ X} [IsIso (r ∣_ O)]
  {b : M ⟶ D.U} {B : AtlasAction D b (r ≫ π)} {c : W ⟶ D.U} {ρ : W ⟶ Sp ℂ}

/-- The old model need only be cartesian over `O` and its finite étale
cover smooth and quasi-compact over the complex numbers. -/
theorem window_of_cover [AlgebraicGeometry.IsNoetherian M]
    (hn : nnNormal M) (hd : Dense ((r ⁻¹ᵁ O : M.Opens) : Set M)) (hb : B.Equivariant A r)
    {p : Y ⟶ X} {j : O.toScheme ⟶ Y} {m : M ⟶ Y}
    (hp : IsPullback j (𝟙 _) p O.ι) (hm : m ≫ p = r)
    (e : V ⟶ Y) [IsFinite e] [Etale e] (σ : V ⟶ Sp ℂ) [Smooth σ] [QuasiCompact σ]
    (d : W ⟶ V) [IsOpenImmersion d] (w : W ⟶ O.toScheme) (eq : d ≫ e = w ≫ j)
    (C : AtlasAction D c ρ) (hc : C.Equivariant A (w ≫ O.ι)) (ec : w ≫ O.ι ≫ π = ρ)
    {H : W.Opens} (hH : C.Saturated H) {Z : SchFT ℂ} (g : H.toScheme ⟶ Z.X) [IsDominant g]
    (hi : C.Invariant H g) (eg : g ≫ Z.π = H.ι ≫ ρ) (target : OpenTarget Z) :
    ComplexWindow B (r ⁻¹ᵁ O) := by
  obtain ⟨V',q,hf,het,hs,L,he,l,hl,cl,el⟩ := extend_sheet hn hd hb hp hm e σ d w eq C hc
  have hq : l ≫ q ≫ r = w ≫ O.ι := by
    rw [← Category.assoc,el,Category.assoc,(sectionOver_cartesian r O).w,Category.id_comp]
  have hπ : l ≫ q ≫ r ≫ π = ρ := by
    simpa only [Category.assoc,ec] using congrArg (· ≫ π) hq
  obtain ⟨hl',hd',hi',eg'⟩ := cl.open_image hπ hH hi eg
  let U := l ''ᵁ H
  have hle : U ≤ q ⁻¹ᵁ (r ⁻¹ᵁ O) := by
    rintro _ ⟨x,_,rfl⟩
    change (l ≫ q ≫ r) x ∈ O
    rw [hq]; exact (w x).property
  let f := openImageMap l H g
  obtain ⟨T,sm,hT,pr,hdim,hbig,R,j',hj,ej⟩ := target
  have := isDominant_restrictTarget U f R
  let k := restrictTarget U f R
  have hdom : IsDominant (k ≫ j') := by unfold k; infer_instance
  obtain ⟨u⟩ := (k ≫ j').denseRange.nonempty
  refine ⟨V',q,hf,het,hs,L,he,targetOpen U f R,⟨u.val,u.property⟩,
    L.saturated_targetOpen U hl' f hi' R,(targetOpen_le U f R).trans hle,
    T,sm,pr,hT,hdim,hbig,k ≫ j',hdom,?_,?_⟩
  · intro T' t x y z
    have eq' := L.invariant_restrictTarget U f hi' R z
    simpa only [k,Category.assoc] using congrArg (· ≫ j') eq'
  · simp only [k,Category.assoc,ej,restrictTarget_ι_assoc,f,U,eg',Scheme.homOfLE_ι_assoc]

/-- On an actual resolution all hypotheses on the old model and on the
smoothness of the cover in `window_of_cover` are automatic. -/
theorem window [IsSFT π] [LocallyOfFiniteType r] [QuasiCompact r]
    (hn : nnNormal M) (hd : Dense ((r ⁻¹ᵁ O : M.Opens) : Set M)) (hb : B.Equivariant A r)
    {P : Resolution.Model (O.ι ≫ π)} {p : P.Y ⟶ X} {m : M ⟶ P.Y}
    (hp : P.Resolves O.ι π p) (hm : m ≫ p = r)
    (e : V ⟶ P.Y) [IsFinite e] [Etale e]
    (d : W ⟶ V) [IsOpenImmersion d] (w : W ⟶ O.toScheme) (eq : d ≫ e = w ≫ P.j)
    (C : AtlasAction D c ρ) (hc : C.Equivariant A (w ≫ O.ι)) (ec : w ≫ O.ι ≫ π = ρ)
    {H : W.Opens} (hH : C.Saturated H) {Z : SchFT ℂ} (g : H.toScheme ⟶ Z.X) [IsDominant g]
    (hi : C.Invariant H g) (eg : g ≫ Z.π = H.ι ≫ ρ) (target : OpenTarget Z) :
    ComplexWindow B (r ⁻¹ᵁ O) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (r ≫ π)
  have := QuasiCompact.compactSpace_of_compactSpace (r ≫ π)
  have : AlgebraicGeometry.IsNoetherian M := {}
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  exact window_of_cover hn hd hb hp.isPullback hm e (e ≫ P.π) d w eq C hc ec hH g hi eg target
end Positive.TheoremSix.Isolated.Normal52
