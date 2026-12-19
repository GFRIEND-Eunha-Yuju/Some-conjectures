import TestDescent56Charts
import TestKlt56Control

/-! The real group in §6.1: algebraize an arbitrary finite detector once.
Every branch receives an action of the same restricted finite image.
This uses no internal period marking or integral structure. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.External Q478.Res Q478.Res.Glue Q478.Cover
open Positive Positive.Active Positive.ResolutionGerms Positive.ResolutionAnalytic
open Positive.Whole Positive.Whole.Seven44 Positive.Whole.ConnectedCurve Positive.PathGeneration
open scoped Classical TensorProduct ENat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 850000
universe u v
namespace Positive.TheoremSix.Descent56
open FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading GenericQuotient
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}

open Isolated Isolated.Normal46 Isolated.Normal50
open Positive.ResolutionFinite Positive.ResolutionArrows OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Geo Positive.PathGeneration.LocalSystem
open KltTopology KltGerm KltTransport KltFibre KltFibrePrime KltLocalFixed Klt56 KltDescent
open private connected_frame at_label preserve from SixKltTransport
open private restrictFrame from SixKltGerm
section Geometry
variable {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- Fix the cover and the modification before the branch or the prime.
At each label the acting subgroup is conjugated, not assumed normal. -/
theorem centre_of_quotient (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (x : π.An s₀) (hx : x.val.support ∉ range i) (a : ↥(p.an hp.over ⁻¹' {x}))
    (q : FiniteImage (FundamentalGroup (P.π.An s₀) a.val)) :
    ∃ C : Centre π x, ∀ l : ℕ, l.Prime → l ∣ Nat.card (restricted a q).range →
      Ideal.span (range C.χ) ≤ Ideal.span ({(l : ℤ)} : Set ℤ) := by
  have := hp.projective
  have := IsProjective.isProper p
  have := IsQuasiProjective.isSeparated P.π
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have : IsSFT P.π := ⟨⟩
  let Y : SchFT ℂ := ⟨P.Y,P.π⟩
  let S := p.an hp.over ⁻¹' {x}
  have : LocallyPathConnectedSpace S := resolution_fibre_lpc p hp.over x
  let σ := MonoidHom.id (FundamentalGroup Y.ratPt a.val)
  have onto : Function.Surjective σ := Function.surjective_id
  obtain ⟨A,e,hf,he,ca,⟨B⟩⟩ := connected_frame (Y := Y) (o := a.val) (σ := σ) onto q
  let g := e.hom ≫ p
  let u := g.toNormalization
  let r := g.fromNormalization
  obtain ⟨fr,nt,sg,_,_⟩ := detector_modification hp e.hom
  have : AlgebraicGeometry.IsIntegral A.X := (g ≫ π).isIntegral_of_smooth
  have : ConnectedSpace ↥g.normalization := u.surjective.connectedSpace u.continuous
  have := LocallyOfFiniteType.isLocallyNoetherian (r ≫ π)
  have it : AlgebraicGeometry.IsIntegral g.normalization := Scheme.isIntegral_of_domain fun z ↦ (nt z).1
  have hit : r.pt (u.pt (B.coord 1).val.val) = x.val := by
    rw [← Scheme.pt.pt_comp,Scheme.Hom.toNormalization_fromNormalization]
    exact congrArg Subtype.val (show p.an hp.over (e.pt (B.coord 1).val) = x from
      (congrArg (p.an hp.over) (B.coord 1).property).trans a.property)
  obtain ⟨Z,v,pv,bv,sv,each⟩ := simultaneous_model hp e.hom x hx
  let C : Centre π x := ⟨_,r,fr,nt,it,detector_etale hp hd hn e.hom,
    (detector_quasiEtale hp hd hn e.hom).2.2.2,⟨⟨_,hit⟩⟩,Z,v,pv,bv,sv,fun t ↦
    ⟨(each t).1,(each t).2.1,(each t).2.2.1⟩⟩
  let H := (restricted a q).range
  let ρ := H.subtype
  have im : ρ.range = (q.map.comp (σ.comp (FundamentalGroup.map
      (⟨Subtype.val,continuous_subtype_val⟩ : C(S,Y.ratPt)) a))).range := by
    exact Subgroup.range_subtype H
  refine ⟨C,?_⟩
  intro l hl div
  let := Fintype.ofFinite H
  let : Fact l.Prime := ⟨hl⟩
  obtain ⟨b,hb⟩ := exists_prime_orderOf_dvd_card l (G := H)
    (by rw [← Nat.card_eq_fintype_card]; exact div)
  apply Ideal.span_le.mpr
  rintro _ ⟨t,rfl⟩
  apply Ideal.mem_span_singleton.mpr
  obtain ⟨z,ez,uz⟩ := meet_branch hp hd hn e.hom e.over x a t
  obtain ⟨k,hk⟩ := B.coord.surjective ⟨z,ez⟩
  have uk : u.pt (B.coord k).val.val = t.val := by rw [hk]; exact uz
  obtain ⟨D,inj,de,move,_⟩ := at_label (S := S) (a := a) e B onto ρ H.subtype_injective im k
  have ord := (orderOf_injective D inj b).trans hb
  refine (each t).2.2.2 l hl (D b) (de b) ord ?_ ?_
  · intro y fix
    exact hl.ne_one (ord.symm.trans (by rw [deck_eq_one_of_fixed e.hom _ (de b) y fix,orderOf_one]))
  · obtain ⟨w,path,dw⟩ := move b
    apply preserve g (D b) (by unfold g; rw [← Category.assoc,de]) _ t.val uk
    rw [dw]
    exact ((joined_iff_same_branch hp hd e.hom e.over x ((restrictFrame a B).coord k).val
      w.val).mp path).symm.trans uk
end Geometry

#print axioms centre_of_quotient
end Positive.TheoremSix.Descent56
