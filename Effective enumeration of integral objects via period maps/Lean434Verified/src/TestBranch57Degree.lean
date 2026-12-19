import TestDescent56Euler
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
open private locallyPathConnected_total from PathStabilizer

/-- Components of the preimage of an exceptional fibre are precisely its
geometric Stein branches. No choice of a marked germ is needed. -/
def components (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    [IsProper p] {A : SchFT ℂ} (e : A.X ⟶ P.Y) [IsFinite e] [Etale e] (w : e ≫ P.π = A.π)
    (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x})) :
    (e ≫ p).fromNormalization.An x.val ≃
      ConnectedComponents ↥(e.an w ⁻¹' (p.an hp.over ⁻¹' {x})) := by
  have := hp.projective
  have := IsQuasiProjective.isSeparated P.π
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have : IsSFT P.π := ⟨⟩
  let b : A ⟶ (⟨P.Y,P.π⟩ : SchFT ℂ) := ⟨e,w⟩
  let S := p.an hp.over ⁻¹' {x}
  let T := e.an w ⁻¹' S
  have : LocallyPathConnectedSpace S := resolution_fibre_lpc p hp.over x
  have : LocallyPathConnectedSpace T := locallyPathConnected_total
    (b.finCovering_pt.covering.restrictPreimage S)
  let g := e ≫ p
  choose z ez uz using fun t ↦ meet_branch hp hd hn (A := A) e w x a t
  let v : g.fromNormalization.An x.val → T := fun t ↦
    ⟨z t, show e.an w (z t) ∈ S from (ez t).symm ▸ a.property⟩
  refine Equiv.ofBijective (fun t ↦ ConnectedComponents.mk (v t)) ⟨?_,?_⟩
  · intro r t h
    have h' := (connectedComponent_eq_iff_joined _ _).mp (ConnectedComponents.coe_eq_coe.mp h)
    exact Subtype.ext ((uz r).symm.trans (((joined_iff_same_branch hp hd e w x (v r) (v t)).mp h').trans (uz t)))
  · intro c
    obtain ⟨u,rfl⟩ := ConnectedComponents.surjective_coe c
    have hc : g.fromNormalization.pt (g.toNormalization.pt u.val.val) = x.val := by
      rw [← Scheme.pt.pt_comp,Scheme.Hom.toNormalization_fromNormalization]
      exact congrArg Subtype.val (show p.an hp.over (e.an w u.val) = x from u.property)
    let t : g.fromNormalization.An x.val := ⟨_,hc⟩
    refine ⟨t,ConnectedComponents.coe_eq_coe.mpr ((connectedComponent_eq_iff_joined _ _).mpr ?_)⟩
    exact (joined_iff_same_branch hp hd e w x (v t) u).mpr (uz t)

/-- One connected finite étale detector. Its precise loss of degree over the
singular centre is the order of the restricted image of the original quotient. -/
theorem degree (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X) [IsProper p]
    (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x}))
    (q : FiniteImage (FundamentalGroup (P.π.An s₀) a.val)) :
    ∃ (A : SchFT ℂ) (e : A.X ⟶ P.Y) (_ : e ≫ P.π = A.π) (_ : IsFinite e) (_ : Etale e),
      ConnectedSpace A.X ∧ Nat.card (e.An a.val.val) = Nat.card q.carrier ∧
      Nat.card ((e ≫ p).fromNormalization.An x.val) * Nat.card (restricted a q).range =
        Nat.card (e.An a.val.val) := by
  have := hp.projective
  have := IsQuasiProjective.isSeparated P.π
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have : IsSFT P.π := ⟨⟩
  let Y : SchFT ℂ := ⟨P.Y,P.π⟩
  let S := p.an hp.over ⁻¹' {x}
  have : LocallyPathConnectedSpace S := resolution_fibre_lpc p hp.over x
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp (connected_of_normal hp hd hn x)
  let σ := MonoidHom.id (FundamentalGroup Y.ratPt a.val)
  have onto : Function.Surjective σ := Function.surjective_id
  obtain ⟨A,e,hf,he,ca,⟨B⟩⟩ := connected_frame (Y := Y) (o := a.val) (σ := σ) onto q
  let b := restrictFrame a B
  have count := (b.branchProfile.component_count b.coord).2
  let E : ↥(e.pt ⁻¹' {a.val}) ≃ e.hom.An a.val.val := {
    toFun := fun z ↦ ⟨z.val.val,congrArg Subtype.val (show e.pt z.val = a.val from z.property)⟩
    invFun := fun z ↦ ⟨⟨z.val,by rw [← e.over,Scheme.pt.pt_comp,z.property]; exact a.val.property⟩,
      Subtype.ext z.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  have deg := Nat.card_congr (B.coord.trans E).symm
  refine ⟨A,e.hom,e.over,hf,he,ca,deg,?_⟩
  have eq := Nat.card_congr (components hp hd hn e.hom e.over x a)
  rw [eq,deg]
  change Nat.card (ConnectedComponents ↥(e.pt ⁻¹' S)) * _ = _
  rw [count]
  exact Subgroup.index_mul_card (restricted a q).range
end Geometry
#print axioms components
#print axioms degree
end Positive.TheoremSix.Descent56
