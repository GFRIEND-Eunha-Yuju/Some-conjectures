import TestBranch57Degree
import TestBranch57Stein
import TestPoint57

/-! A real period germ that fails to descend forces an affine Stein
algebra with at most half as many distinct values as sheets, realized on
one connected finite étale cover of the given resolution. -/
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
section Geometry
variable {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- Exact degree formula with the *algebraic* Stein primes, including
when the scheme fibre is nonreduced. -/
theorem stein_degree [IsAffine X] (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x}))
    (q : FiniteImage (FundamentalGroup (P.π.An s₀) a.val)) :
    ∃ (A : Scheme.{0}) (e : A ⟶ P.Y) (_ : IsFinite e) (_ : Etale e),
      AlgebraicGeometry.IsIntegral A ∧ IsNoetherian A ∧ Nat.card (e.An a.val.val) = Nat.card q.carrier ∧
      Nat.card ↥(branches (e ≫ p) x.val.support) * Nat.card (restricted a q).range =
        Nat.card (e.An a.val.val) := by
  have := hp.projective
  have := IsProjective.isProper p
  obtain ⟨A,e,w,hf,he,hc,hnq,eq⟩ := degree hp hd hn x a q
  let g := e ≫ p
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have : IsFinite g.fromNormalization := nf_fromNormalization g π
  have : AlgebraicGeometry.IsIntegral A.X := (e ≫ P.π).isIntegral_of_smooth
  have : IsNoetherian A.X := by
    have := LocallyOfFiniteType.isLocallyNoetherian A.π
    have := QuasiCompact.compactSpace_of_compactSpace A.π
    infer_instance
  refine ⟨A.X,e,hf,he,‹_›,‹_›,hnq,?_⟩
  rw [Nat.card_congr ((steinBranches g x.val.support).trans (Point57.normalizationEquiv g x).symm)]
  exact eq
end Geometry

section Given
variable {I : Scheme.{0}} {i : I ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ J.reduced.obj.π)} {p : P.Y ⟶ J.reduced.obj.X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {H : Data W}
    {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
    {hΓ : Γ ≤ realIsometries H.Q} {period : J.obj.ratPt → Set (H.Domain β)}
/-- Quantitative failure at a singular point of the original atlas; the
numerical defect is stated with no auxiliary period markings. -/
theorem stein_defect [IsAffine R.U] (hn : nnNormal J.reduced.obj.X)
    (hp : P.Resolves i J.reduced.obj.π p) (hd : DenseRange i)
    (hf : ∀ c, (period ⁻¹' {c}).Finite) (ha : ∀ r, period (J.source r) = period (J.target r))
    (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ p.an hp.over))
    (no : ¬ ∃ L : H.Lifts.{0} β Γ hΓ J.reduced, Pure.Projects (J := J) period L) :
    ∃ x : J.reduced.obj.ratPt, x.val.support ∉ J.reduced.obj.π.smoothLocus ∧
      x.val.support ∉ range i ∧ ∀ a : ↥(p.an hp.over ⁻¹' {x}),
      ∃ (A : Scheme.{0}) (e : A ⟶ P.Y) (_ : IsFinite e) (_ : Etale e),
        AlgebraicGeometry.IsIntegral A ∧ IsNoetherian A ∧
        let b := Nat.card ↥(branches (e ≫ p) x.val.support)
        let d := Nat.card (e.An a.val.val)
        0 < b ∧ b ∣ d ∧ 2 * b ≤ d := by
  let := H.flagAction β Γ hΓ
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : IsAffine (AtlasReduction.atlas R).U := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  obtain ⟨x,hx⟩ := not_forall.mp (mt (charts_of_flags (Γ := Γ) (hΓ := hΓ) hf ha) no)
  obtain ⟨hs,hi,det⟩ := finite_obstruction hn hp hd hl hx
  refine ⟨x,hs,hi,?_⟩
  intro a
  obtain ⟨q,γ,hγ⟩ := det a
  obtain ⟨A,e,fe,ee,ia,na,deg,eq⟩ := stein_degree hp hd hn x a q
  obtain ⟨l,pl,div⟩ := prime_factor a q γ hγ
  have ht : 2 ≤ Nat.card (restricted a q).range := pl.two_le.trans (Nat.le_of_dvd Nat.card_pos div)
  have hd' : 0 < Nat.card (e.An a.val.val) := by rw [deg]; exact Nat.card_pos
  refine ⟨A,e,fe,ee,ia,na,?_,⟨_,eq.symm⟩,?_⟩
  · rw [← eq] at hd'
    exact Nat.pos_of_mul_pos_right hd'
  · rw [← eq, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ ht
end Given
#print axioms stein_degree
#print axioms stein_defect
end Positive.TheoremSix.Descent56
