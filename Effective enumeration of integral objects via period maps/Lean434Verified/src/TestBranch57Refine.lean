import TestBranch57Defect

/-! The algebraic Stein count is unchanged on a proper birational refinement of the detector. -/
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
open Q478.Discrepancy56

variable {B T X : Scheme.{0}} [IsAffine X] [IsAffine T]

/-- Global functions are constant on connected subsets of a closed fibre.
The affine Stein primes are discrete there even when the fibre is not reduced. -/
private theorem constant_stein [IsNoetherian B] (g : B ⟶ X) [IsProper g]
    (x : X) (hx : IsClosed ({x} : Set X)) {U : Set B} (hu : _root_.IsPreconnected U)
    (hs : U ⊆ g ⁻¹' {x}) : (B.toSpecΓ '' U).Subsingleton := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  by_contra hne
  let S := B.toSpecΓ '' (g ⁻¹' {x}) \ {B.toSpecΓ a}
  have hS : IsClosed S := by
    rw [show S = ⋃ t ∈ S, ({t} : Set (PrimeSpectrum Γ(B, ⊤))) by ext; simp]
    apply ((finite_values g x hx).subset (show S ⊆ _ from sdiff_subset)).isClosed_biUnion
    rintro _ ⟨⟨w, hw, rfl⟩, _⟩
    exact closed_value g x hx _ hw
  have hd := hu.image _ B.toSpecΓ.continuous.continuousOn
  have cov : B.toSpecΓ '' U ⊆ Sᶜ ∪ {B.toSpecΓ a}ᶜ := by
    intro t _
    by_cases he : t ∈ S
    · exact Or.inr he.2
    · exact Or.inl he
  obtain ⟨w,hw,h1,h2⟩ := hd _ _ hS.isOpen_compl (closed_value g x hx a (hs ha)).isOpen_compl
    cov ⟨_,⟨a,ha,rfl⟩,fun h ↦ h.2 rfl⟩ ⟨_,⟨b,hb,rfl⟩,Ne.symm hne⟩
  exact h1 ⟨image_mono hs hw,h2⟩

/-- The comparison uses the actual affine target, not a chosen permutation of a fibre. -/
theorem branches_via [IsNoetherian B] (v : B ⟶ T) [IsProper v] [Surjective v]
    (r : T ⟶ X) [IsFinite r] (x : X) (hx : IsClosed ({x} : Set X))
    (hc : ∀ t : ↥(r ⁻¹' {x}), _root_.IsPreconnected (v ⁻¹' {t.val})) :
    Nat.card (branches (v ≫ r) x) = Nat.card ↥(r ⁻¹' {x}) := by
  choose z hz using fun t : ↥(r ⁻¹' {x}) ↦ v.surjective t.val
  let f : ↥(r ⁻¹' {x}) → branches (v ≫ r) x := fun t ↦ ⟨B.toSpecΓ (z t), by
    rw [branches_eq]
    exact ⟨z t,by rw [mem_preimage,Scheme.Hom.comp_apply,hz]; exact t.property,rfl⟩⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro t u eq
    have h := congrArg (fun b : branches (v ≫ r) x ↦ Spec.map v.appTop b.val) eq
    change Spec.map v.appTop (B.toSpecΓ (z t)) = Spec.map v.appTop (B.toSpecΓ (z u)) at h
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Scheme.toSpecΓ_naturality,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz, hz] at h
    exact Subtype.ext (T.toSpecΓ.isOpenEmbedding.injective h)
  · rintro ⟨b,hb⟩
    rw [branches_eq] at hb
    obtain ⟨w,hw,rfl⟩ := hb
    let t : ↥(r ⁻¹' {x}) := ⟨v w,hw⟩
    have sub : v ⁻¹' {t.val} ⊆ (v ≫ r) ⁻¹' {x} := by
      intro a ha
      rw [mem_preimage, Scheme.Hom.comp_apply, show v a = t.val from ha]
      exact t.property
    exact ⟨t,Subtype.ext (constant_stein _ x hx (hc t) sub ⟨_,hz t,rfl⟩ ⟨w,rfl,rfl⟩)⟩

#print axioms branches_via
end Positive.TheoremSix.Descent56
