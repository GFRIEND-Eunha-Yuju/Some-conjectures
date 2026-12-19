import TestKlt56Branch

/-! # A simultaneous SNC model for all branches and all deck operators -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Vojta.Geometry
open Q478.Res Q478.Res.Glue Positive.ResolutionAnalytic Positive.PathGeneration
open Positive.PathGeneration.AtlasReduction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 1800000
namespace Positive.TheoremSix.Klt56
open KltDescent KltGerm
open private resolve_point_fibre birat_etale snc_one_branch from TestKltGeometry44SNC
open private lift_normalization from SixKltGerm
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {X I A : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- The quantifiers over branches, primes, and operators are all *inside*
the choice of one smooth projective modification over the normalization. -/
theorem simultaneous_model (hp : P.Resolves i π p) (e : A ⟶ P.Y) [IsFinite e] [Etale e]
    (x : π.An s₀) (hx : x.val.support ∉ range i) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let u := (e ≫ p).toNormalization
    let r := (e ≫ p).fromNormalization
    ∃ (B : Scheme.{0}) (v : B ⟶ (e ≫ p).normalization),
      IsProjective v ∧ Birat v ∧ Smooth (v ≫ r ≫ π) ∧ ∀ t : r.An x.val,
        let F := pullback v t.val.hom
        let f := ι F ≫ pullback.snd v t.val.hom
        ConnectedSpace ↥(red F) ∧ Function.Bijective ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom ∧
        (∃ (L : Type) (_ : Finite L) (D : L → B.IdealSheafData), (v ≫ r ≫ π).SNC D ∧
          (∀ j, IsIrreducible ((D j).support : Set B)) ∧
          ∀ y : B, v y = t.val.support ↔ ∃ j, y ∈ (D j).support) ∧
        ∀ l : ℕ, l.Prime → ∀ d : End A, d ≫ e = e → orderOf d = l →
          (∀ z : A.pt ℂ, d.pt z ≠ z) → (∀ z : A.pt ℂ, u.pt z = t.val → u.pt (d.pt z) = t.val) →
          (l : ℤ) ∣ euler f := by
  have := hp.projective
  have := IsProjective.isProper p
  intro u r
  obtain ⟨fr,_,_,hu,bu⟩ := detector_modification hp e
  obtain ⟨Z,q,proj,sur,bq,n,E,snc,all⟩ := resolve_point_fibre hp x hx
  let B := pullback q e
  let j := pullback.fst q e
  let m := pullback.snd q e
  let v := m ≫ u
  have cm : j ≫ q = m ≫ e := pullback.condition
  have bm : Birat m := birat_etale q bq e
  have pm : IsProjective m := inferInstance
  have pv : IsProjective v := IsProjective.comp m u
  have comp : v ≫ r = (j ≫ q) ≫ p := by
    rw [cm,Category.assoc,Category.assoc,
      show u ≫ r = e ≫ p from Scheme.Hom.toNormalization_fromNormalization _]
  have factor : v ≫ r ≫ π = j ≫ q ≫ P.π := by
    rw [← Category.assoc,comp,Category.assoc,hp.over,Category.assoc]
  have snc' := snc.precomp j
  rw [← factor] at snc'
  refine ⟨B,v,pv,bm.comp bu,snc'.smooth,?_⟩
  intro t F f
  have tt : (r ≫ π).pt t.val = s₀ := by rw [Scheme.pt.pt_comp,t.property,x.property]
  obtain ⟨_,conn,bij⟩ := refined_fibre_sections hp e m bm snc'.smooth ⟨t.val,tt⟩
  refine ⟨conn,bij,?_,?_⟩
  · have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
    have := QuasiCompact.compactSpace_of_compactSpace P.π
    have := IsProjective.isProper q
    have := QuasiCompact.compactSpace_of_compactSpace q
    have := QuasiCompact.compactSpace_of_compactSpace j
    refine snc_one_branch _ v r t.val.support _ snc' (fun y ↦ ?_)
    have rt : r t.val.support = x.val.support := by rw [← Scheme.pt.support_pt,t.property]
    rw [rt,← Scheme.Hom.comp_apply,comp,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,all]
    simp only [Scheme.IdealSheafData.support_comap]; rfl
  · obtain ⟨a,ha⟩ := lift_normalization (e ≫ p) x.val t
    intro l hl d de ord free pres
    exact branch_dvd q e u t.val a.val ha l hl d de ord free pres

#print axioms simultaneous_model
end Positive.TheoremSix.Klt56
