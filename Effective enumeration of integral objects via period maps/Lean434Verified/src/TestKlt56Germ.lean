import TestKlt56Model
import TestKlt56Etale

/-! # The prime support of period monodromy on one simultaneous SNC model -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Res Q478.Res.Glue Q478.Res.LiftGerm Q478.Cover Positive.ResolutionAnalytic
open Positive.PathGeneration Positive.PathGeneration.AtlasReduction
open Positive.PathGeneration.LocalSystem Positive.ResolutionGerms
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 1950000
namespace Positive.TheoremSix.Klt56
open KltDescent KltGerm KltTransport KltFibre KltTopology KltFibrePrime
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {period : π.An s₀ → Set (Fil V)}

/-- Choose `r,v` once, even before asking whether there is any obstruction.
Each prime divisor for any basepoint upstairs divides the intrinsic Euler
number of *each* reduced fibre of this same model above `x`. -/
theorem germ_primes (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) (x : π.An s₀) (hx : x.val.support ∉ range i) :
    ∃ (T : Scheme.{0}) (r : T ⟶ X), IsFinite r ∧ nnNormal T ∧ AlgebraicGeometry.IsIntegral T ∧
      Etale (r ∣_ π.smoothLocus) ∧ (∀ z, Order.coheight z ≤ 1 → r.EtaleAt z) ∧ Nonempty (r.An x.val) ∧
      ∃ (B : Scheme.{0}) (v : B ⟶ T), IsProjective v ∧ Birat v ∧ Smooth (v ≫ r ≫ π) ∧
      ∀ t : r.An x.val,
        let F := pullback v t.val.hom
        let f := ι F ≫ pullback.snd v t.val.hom
        ConnectedSpace ↥(red F) ∧ Function.Bijective ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom ∧
        (∃ (L : Type) (_ : Finite L) (D : L → B.IdealSheafData), (v ≫ r ≫ π).SNC D ∧
          (∀ j, IsIrreducible ((D j).support : Set B)) ∧
          ∀ y : B, v y = t.val.support ↔ ∃ j, y ∈ (D j).support) ∧
        ∀ (a : ↥(p.an hp.over ⁻¹' {x})) (l : ℕ), l.Prime →
          l ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {x}) a) → (l : ℤ) ∣ euler f := by
  have := hp.projective
  have := IsProjective.isProper p
  obtain ⟨y,hy⟩ := (connected_of_normal hp hd hn x).nonempty
  obtain ⟨A,e,hf,he,ca,_,reach,test⟩ := prime_actions hp hd hn h y
  obtain ⟨w⟩ := (reach y).mpr (Joined.refl _)
  let g := e ≫ p
  let u := g.toNormalization
  let r := g.fromNormalization
  have hit : r.pt (u.pt w.val) = x.val := by
    rw [← Scheme.pt.pt_comp,Scheme.Hom.toNormalization_fromNormalization]
    unfold g
    rw [Scheme.pt.pt_comp,w.property]
    exact congrArg Subtype.val (show p.an hp.over y = x from hy)
  obtain ⟨fr,nt,sg,_,_⟩ := detector_modification hp e
  have : AlgebraicGeometry.IsIntegral A.X := (g ≫ π).isIntegral_of_smooth
  have : ConnectedSpace ↥g.normalization := u.surjective.connectedSpace u.continuous
  have := LocallyOfFiniteType.isLocallyNoetherian (r ≫ π)
  have it : AlgebraicGeometry.IsIntegral g.normalization := Scheme.isIntegral_of_domain fun z ↦ (nt z).1
  obtain ⟨B,v,pv,bv,sv,each⟩ := simultaneous_model hp e x hx
  refine ⟨_,r,fr,nt,it,detector_etale hp hd hn e,(detector_quasiEtale hp hd hn e).2.2.2,
    ⟨⟨_,hit⟩⟩,B,v,pv,bv,sv,?_⟩
  intro t F f
  obtain ⟨conn,bij,snc,all⟩ := each t
  refine ⟨conn,bij,snc,?_⟩
  intro a l pl div
  obtain ⟨d,de,ord,free,pres⟩ := (test x a t l pl).mp div
  exact all l pl d de ord free pres

#print axioms germ_primes
end Positive.TheoremSix.Klt56
