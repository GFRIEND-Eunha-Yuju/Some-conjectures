import GroupoidInvariant
import Mathlib.RingTheory.Adjoin.Tower
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-! # Finite type of affine orbit targets

Artin–Tate applies to a finite map with injective pullback on functions. For the
invariant quotient this injection holds even if the schemes have nilpotents.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence Positive.PathGeneration

namespace Positive.Active.GroupoidInvariant
universe u

/-- Artin–Tate in the ring homomorphism form used on global sections. -/
theorem finiteType_of_finite_injective {K B C : Type*} [CommRing K] [CommRing B]
    [CommRing C] [IsNoetherianRing K] (f : K →+* B) (g : B →+* C)
    (hg : Function.Injective g) (hfin : g.Finite) (hft : (g.comp f).FiniteType) :
    f.FiniteType := by
  let : Algebra K B := f.toAlgebra
  let : Algebra B C := g.toAlgebra
  let : Algebra K C := (g.comp f).toAlgebra
  have : IsScalarTower K B C := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have hC : Algebra.FiniteType K C := hft
  have hBC : Module.Finite B C := hfin
  exact ⟨fg_of_fg_of_fg K B C hC.out hBC.1 hg⟩

section Affine
variable {X Z S : Scheme.{u}} [IsAffine Z] [IsAffine S] [IsLocallyNoetherian S]
    (c : X ⟶ Z) [IsFinite c] (π : Z ⟶ S) {p : X ⟶ S} [LocallyOfFiniteType p]

/-- The source is automatically affine. Only local finite type of `p` is required. -/
theorem isSFT_of_finite_injective (hc : Function.Injective c.appTop.hom)
    (hπ : c ≫ π = p) : IsSFT π := by
  have : IsAffine X := isAffine_of_isAffineHom c
  have : IsNoetherianRing Γ(S, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top S⟩
  have hft : (c ≫ π).appTop.hom.FiniteType := by
    rw [hπ]
    exact HasRingHomProperty.appTop @LocallyOfFiniteType p inferInstance
  rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] at hft
  have : LocallyOfFiniteType π :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mpr
      (finiteType_of_finite_injective π.appTop.hom c.appTop.hom hc c.finite_appTop hft)
  exact {}

/-- A scheme-theoretically dominant finite map suffices over a nonreduced target. -/
theorem isSFT_of_finite_dense [IsSchemeTheoreticallyDominant c] (hπ : c ≫ π = p) :
    IsSFT π :=
  isSFT_of_finite_injective c π (c.app_injective ⊤) hπ

/-- For a reduced target, topological surjectivity supplies the needed injection. -/
theorem isSFT_of_finite_surjective [IsReduced Z] [Surjective c] (hπ : c ≫ π = p) :
    IsSFT π := by
  have := IsSchemeTheoreticallyDominant.of_isDominant c
  exact isSFT_of_finite_dense c π hπ
end Affine

section Chart
variable {S : Scheme.{u}} {D : Atlas S} {B A : Type u} [CommRing B] [CommRing A]
    (d : Chart D B A)

/-- Pullback from the invariant quotient is the subring inclusion in chart coordinates. -/
theorem Chart.quotientMap_dense : IsSchemeTheoreticallyDominant d.quotientMap := by
  have : IsSchemeTheoreticallyDominant (Sp.map (algebraMap d.invariants B)) :=
    dense_specMap (CommRingCat.ofHom (algebraMap d.invariants B)) (fun _ _ e ↦ Subtype.ext e)
  unfold Chart.quotientMap
  infer_instance

/-- Any factorization of the structure map through the invariant quotient is SFT. -/
theorem Chart.isSFT_target [IsAffine S] [IsLocallyNoetherian S] [GroupoidLaws D]
    [IsFinite D.s] [LocallyOfFiniteType D.p] (π : Sp d.invariants ⟶ S)
    (hπ : d.quotientMap ≫ π = D.p) : IsSFT π := by
  have := d.finite_over_base
  have := d.quotientMap_dense
  exact isSFT_of_finite_dense d.quotientMap π hπ
end Chart

/-- Change an affine test target to its spectrum of global sections. -/
theorem desc_to_affine {S Z Y : Scheme.{u}} {D : Atlas S} (c : D.U ⟶ Z)
    (hdesc : ∀ {T : Type u} [CommRing T] (g : D.U ⟶ Sp T), D.s ≫ g = D.t ≫ g →
      ∃! f : Z ⟶ Sp T, c ≫ f = g) [IsAffine Y] (g : D.U ⟶ Y) (hg : D.s ≫ g = D.t ≫ g) :
    ∃! f : Z ⟶ Y, c ≫ f = g := by
  obtain ⟨r, hr, hu⟩ := hdesc (T := Γ(Y, ⊤)) (g ≫ Y.isoSpec.hom)
    (by rw [← Category.assoc, hg, Category.assoc])
  refine ⟨r ≫ Y.isoSpec.inv, ?_, ?_⟩
  · change c ≫ r ≫ Y.isoSpec.inv = g
    rw [← Category.assoc, hr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · intro f hf
    apply (cancel_mono Y.isoSpec.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply hu
    change c ≫ f ≫ Y.isoSpec.hom = g ≫ Y.isoSpec.hom
    rw [← Category.assoc, hf]

/-- The universal property returned by `affine_quotient` forces schematic dominance.
The factor through the scheme-theoretic image descends to a section of the image
immersion. This uses neither reducedness nor a chosen presentation of the quotient. -/
theorem dense_of_desc_affine {S Z : Scheme.{u}} {D : Atlas S} [IsAffine Z]
    (c : D.U ⟶ Z) (hc : D.s ≫ c = D.t ≫ c)
    (hdesc : ∀ {T : Type u} [CommRing T] (g : D.U ⟶ Sp T), D.s ≫ g = D.t ≫ g →
      ∃! f : Z ⟶ Sp T, c ≫ f = g) : IsSchemeTheoreticallyDominant c := by
  have : IsAffine c.image := isAffine_of_isAffineHom c.imageι
  have him : D.s ≫ c.toImage = D.t ≫ c.toImage := by
    apply (cancel_mono c.imageι).mp
    rw [Category.assoc, Category.assoc, c.toImage_imageι, hc]
  obtain ⟨i, hi, -⟩ := desc_to_affine (D := D) c hdesc c.toImage him
  have hsec : i ≫ c.imageι = 𝟙 Z := by
    apply (desc_to_affine (D := D) c hdesc c hc).unique
    · rw [← Category.assoc, hi, c.toImage_imageι]
    · exact Category.comp_id _
  have hd := IsSchemeTheoreticallyDominant.of_precomp i c.imageι
    (by rw [hsec]; infer_instance)
  exact ⟨c.ker_imageι.symm.trans hd.ker_eq_bot⟩

/-- The affine quotient packaged over its original base, retaining the universal
property, finiteness and surjectivity. For `S = Sp ℂ` the target is a `SchFT ℂ`. -/
theorem affine_quotient_sft {S : Scheme.{u}} [IsAffine S] [IsLocallyNoetherian S]
    (D : Atlas S) [GroupoidLaws D] [IsFinite D.s] [IsAffine D.U] [LocallyOfFiniteType D.p] :
    ∃ (Z : SFT S) (_ : IsAffine Z.X) (q : D.U ⟶ Z.X),
      q ≫ Z.π = D.p ∧ D.s ≫ q = D.t ≫ q ∧ IsFinite q ∧ Surjective q ∧
      IsSchemeTheoreticallyDominant q ∧
      ∀ {T : Type u} [CommRing T] (g : D.U ⟶ Sp T), D.s ≫ g = D.t ≫ g →
        ∃! f : Z.X ⟶ Sp T, q ≫ f = g := by
  obtain ⟨Z, hZ, q, hq, hfin, hsur, hdesc⟩ := affine_quotient D
  have hd := dense_of_desc_affine (D := D) q hq hdesc
  obtain ⟨π, hπ, -⟩ := desc_to_affine (D := D) q hdesc D.p D.over
  have hsft := isSFT_of_finite_dense q π hπ
  exact ⟨⟨Z, π⟩, hZ, q, hπ, hq, hfin, hsur, hd, hdesc⟩

end Positive.Active.GroupoidInvariant
end
