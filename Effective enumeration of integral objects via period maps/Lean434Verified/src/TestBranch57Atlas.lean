import TestBranch57Wall
import TestBranch57Restrict
/-! From a failed period chart to the first jump on the component of the centre. -/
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
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Positive.Point57

section SchemeBase
variable {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π] [IsAffine X]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- Actual zero-boundary klt conditions on every connected component. -/
def ComponentKlt (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π] (hn : nnNormal X) : Prop :=
  ∀ (C : X.Opens) (_ : IsClosedImmersion C.ι) (_ : ConnectedSpace C.toScheme)
      (_ : IsSFT (C.ι ≫ π)),
    ZeroKlt (baseVariety (C.ι ≫ π) (Active.nnNormal_of_open C.ι hn))
      (base_normal _ (Active.nnNormal_of_open C.ι hn))

/-- The modification used to witness the defect still factors through
that part of the supplied resolution lying over the very same component. -/
def ComponentLoss (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π] (hn : nnNormal X)
    (p : P.Y ⟶ X) (x : π.An s₀) : Prop :=
  let C := component π hn x.val.support
  ∃ (_ : ConnectedSpace C.toScheme) (_ : IsSFT (C.ι ≫ π)) (_ : IsAffine C.toScheme)
    (hx : x.val.support ∈ C),
    let B := baseVariety (C.ι ≫ π) (Active.nnNormal_of_open C.ι hn)
    letI := B.integral
    let z := (liftPoint C x hx).val.support
    IsClosed ({z} : Set B.scheme) ∧ genericPoint B.scheme ≠ z ∧
    ∃ (Y : BirationalModel B) (q : Y.variety.scheme ⟶ (p ⁻¹ᵁ C).toScheme),
      IsProjective q ∧ Surjective q ∧ Birat q ∧ Y.morphism = q ≫ (p ∣_ C) ∧
      Smooth Y.variety.structural ∧ PointFibre Y z ∧
      JumpLoss (base_normal _ (Active.nnNormal_of_open C.ι hn)) Y z

theorem component_loss (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (hk : ComponentKlt π hn) (x : π.An s₀) (hx : x.val.support ∉ range i)
    (det : ∀ a : ↥(p.an hp.over ⁻¹' {x}),
        ∃ (Q : FiniteImage (FundamentalGroup (P.π.An s₀) a.val))
          (γ : FundamentalGroup ↥(p.an hp.over ⁻¹' {x}) a), restricted a Q γ ≠ 1) :
    ComponentLoss (P := P) π hn p x := by
  let C := component π hn x.val.support
  obtain ⟨mem,_,_,ci,hc,haf,hft,hn'⟩ := component_spec π hn x.val.support
  let B := baseVariety (C.ι ≫ π) hn'
  have hB : B.IsNormal := base_normal _ hn'
  let x' := liftPoint C x mem
  have hp' := restrict_resolves hp C
  have hd' := restrict_dense hd C
  have hx' : x'.val.support ∉ range (i ∣_ C) := mt (liftPoint_mem_range i C x mem).mp hx
  have bad : ∀ a : ↥((p ∣_ C).an hp'.over ⁻¹' {x'}),
      ∃ (A : Scheme.{0}) (e : A ⟶ (restrictModel hp C).Y) (_ : IsFinite e) (_ : Etale e),
        AlgebraicGeometry.IsIntegral A ∧ IsNoetherian A ∧
        let b := Nat.card (branches (e ≫ (p ∣_ C)) x'.val.support)
        let d := Nat.card (e.An a.val.val)
        0 < b ∧ b ∣ d ∧ 2 * b ≤ d := by
    intro a
    let E := restrictFiber hp C x mem
    let f : C((restrictModel hp C).π.An s₀,P.π.An s₀) :=
      ⟨(p ⁻¹ᵁ C).ι.an (π' := P.π) rfl,(p ⁻¹ᵁ C).ι.continuous_an rfl⟩
    obtain ⟨q,γ,hγ⟩ := det (E a)
    obtain ⟨q',δ,hδ⟩ := restrict_detector f E (fun _ ↦ rfl) a q γ hγ
    obtain ⟨A,e,fe,ee,ia,na,deg,eq⟩ := stein_degree hp' hd' hn' x' a q'
    obtain ⟨l,pl,div⟩ := prime_factor a q' δ hδ
    have ht : 2 ≤ Nat.card (restricted a q').range := pl.two_le.trans (Nat.le_of_dvd Nat.card_pos div)
    have hd'' : 0 < Nat.card (e.An a.val.val) := by rw [deg]; exact Nat.card_pos
    refine ⟨A,e,fe,ee,ia,na,?_,⟨_,eq.symm⟩,?_⟩
    · rw [← eq] at hd''
      exact Nat.pos_of_mul_pos_right hd''
    · rw [← eq, Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ ht
  obtain ⟨hcl,hg,Y,q,pr,sur,bq,eq,sm,snc,above,half⟩ := defect_model (X := B) hp' hd' x' hx' bad
  exact ⟨hc,hft,haf,mem,hcl,hg,Y,q,pr,sur,bq,eq,sm,snc,
    jump_loss hB (hk C ci hc hft) Y x' hcl hg snc above half⟩
end SchemeBase

section Given
variable {I : Scheme.{0}} {i : I ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ J.reduced.obj.π)} {p : P.Y ⟶ J.reduced.obj.X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {H : Data W}
    {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
    {hΓ : Γ ≤ realIsometries H.Q} {period : J.obj.ratPt → Set (H.Domain β)}
/-- No connectedness, quotient presentation or vanishing assumptions on the
reduced atlas. This proves a necessary obstruction, not its exclusion. -/
theorem atlas_loss [IsAffine R.U] (hn : nnNormal J.reduced.obj.X)
    (hk : letI : IsSFT J.reduced.obj.π := J.reduced.objFT; ComponentKlt J.reduced.obj.π hn)
    (hp : P.Resolves i J.reduced.obj.π p) (hd : DenseRange i)
    (hf : ∀ c, (period ⁻¹' {c}).Finite) (ha : ∀ r, period (J.source r) = period (J.target r))
    (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ p.an hp.over))
    (no : ¬ ∃ L : H.Lifts.{0} β Γ hΓ J.reduced, Pure.Projects (J := J) period L) :
    letI : IsSFT J.reduced.obj.π := J.reduced.objFT
    ∃ x : J.reduced.obj.ratPt, x.val.support ∉ J.reduced.obj.π.smoothLocus ∧
      x.val.support ∉ range i ∧ ComponentLoss (P := P) J.reduced.obj.π hn p x := by
  let := H.flagAction β Γ hΓ
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : IsAffine (AtlasReduction.atlas R).U := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  obtain ⟨x,hx⟩ := not_forall.mp (mt (charts_of_flags (Γ := Γ) (hΓ := hΓ) hf ha) no)
  obtain ⟨hs,hi,det⟩ := finite_obstruction hn hp hd hl hx
  exact ⟨x,hs,hi,component_loss hp hd hn hk x hi det⟩

#print axioms ComponentKlt
#print axioms component_loss
#print axioms atlas_loss
end Given
end Positive.TheoremSix.Descent56
