import TestNormal52Window
import WholeCoverSaturation

/-! # A window from a smooth model over the complex node

Only the isomorphism over the smooth locus and the density of its inverse
image are used to restrict the old sheet. No choice of resolution data is
needed on the smooth model. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue Q478.Cover
open HypothesisCut AtlasAction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.TheoremSix.Isolated.Normal52
open Strict46 Strict49
variable {S X M Y V W : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : X ⟶ D.U} {π : X ⟶ Sp ℂ} [IsSFT π] {A : AtlasAction D a π}
  {r : M ⟶ X} [IsIso (r ∣_ π.smoothLocus)] [LocallyOfFiniteType r] [QuasiCompact r]
  {b : M ⟶ D.U} {B : AtlasAction D b (r ≫ π)} {c : W ⟶ D.U} {ρ : W ⟶ Sp ℂ}

/-- A finite étale cover of the smooth model suffices. Its equivariant open
sheet may meet the exceptional locus and need not be dense in the cover. -/
theorem window_of_smooth (hn : nnNormal M)
    (hd : Dense ((r ⁻¹ᵁ π.smoothLocus : M.Opens) : Set M)) (hb : B.Equivariant A r)
    {p : Y ⟶ X} {m : M ⟶ Y} [IsIso (p ∣_ π.smoothLocus)]
    (hpD : Dense ((p ⁻¹ᵁ π.smoothLocus : Y.Opens) : Set Y))
    [Smooth (p ≫ π)] [QuasiCompact (p ≫ π)] (hm : m ≫ p = r)
    (e : V ⟶ Y) [IsFinite e] [Etale e] (d : W ⟶ V) [IsOpenImmersion d]
    (C : AtlasAction D c ρ) (hc : C.Equivariant A (d ≫ e ≫ p)) (ec : d ≫ e ≫ p ≫ π = ρ)
    {H : W.Opens} (hH : C.Saturated H) {Z : SchFT ℂ} (g : H.toScheme ⟶ Z.X) [IsDominant g]
    (hi : C.Invariant H g) (eg : g ≫ Z.π = H.ι ≫ ρ) (target : OpenTarget Z) :
    ComplexWindow B (r ⁻¹ᵁ π.smoothLocus) := by
  let O := π.smoothLocus
  let f := d ≫ e ≫ p
  let R := f ⁻¹ᵁ O
  have dr : IsDominant R.ι := by
    constructor
    rw [DenseRange,R.range_ι]
    exact (hpD.preimage e.isOpenMap).preimage d.isOpenMap
  have hr : C.Saturated R := hc.saturated_preimage (IsolatedCentre.smooth_open A)
  have incl : (C.restrict hr).Equivariant C R.ι := C.restrict_equivariant hr
  let w := f ∣_ O
  have fw : w ≫ O.ι = R.ι ≫ f := morphismRestrict_ι ..
  have hw : (C.restrict hr).Equivariant A (w ≫ O.ι) := by
    rw [fw]
    intro T s x y z
    simpa only [Category.assoc] using hc (incl z)
  have ow : w ≫ O.ι ≫ π = R.ι ≫ ρ := by
    rw [← Category.assoc,fw,Category.assoc]
    simp only [f,Category.assoc,ec]
  have eq : (R.ι ≫ d) ≫ e = w ≫ sectionOver p O := by
    apply unique_over_open (sectionOver_cartesian p O) (i := w)
    · rw [fw,Category.assoc,Category.assoc]
    · rw [Category.assoc,(sectionOver_cartesian p O).w,Category.id_comp]
  let K := R.ι ⁻¹ᵁ H
  let u := R.ι ∣_ H
  have eu : u ≫ H.ι = K.ι ≫ R.ι := morphismRestrict_ι ..
  have : IsDominant u := isDominant_fst_of_isPullback_open
    (isPullback_morphismRestrict R.ι H) H.ι.isOpenMap
  have := LocallyOfFiniteType.isLocallyNoetherian (r ≫ π)
  have := QuasiCompact.compactSpace_of_compactSpace (r ≫ π)
  have : AlgebraicGeometry.IsNoetherian M := {}
  refine window_of_cover hn hd hb (sectionOver_cartesian p O) hm e (e ≫ p ≫ π) (R.ι ≫ d)
    w eq (C.restrict hr) hw ow (incl.saturated_preimage hH) (u ≫ g) ?_ ?_ target
  · intro T s x y z
    rw [← Category.assoc,← Category.assoc]
    apply hi
    simpa only [Category.assoc,eu] using incl z
  · rw [Category.assoc,eg,← Category.assoc,eu,Category.assoc]
end Positive.TheoremSix.Isolated.Normal52
