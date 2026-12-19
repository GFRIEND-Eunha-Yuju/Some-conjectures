import TestPositive51Window

/-! # Trivial return on the actual positive sheet, at every smooth centre -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open Filter Set Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Twelve.PeriodFrames Q478.Hodge
open Q478.Res Q478.Res.Glue Q478.Hodge.PeriodTransport
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Positive.Resolved Positive.OrderComparison Positive.Active.LogPullback
open Positive.PathGeneration.LocalSystem
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] discreteGL discreteGL_spec WindowCompletion.sm
  WindowCompletion.integral WindowCompletion.proj WindowCompletion.inc
  FinitePatch.irr FinitePatch.sm FinitePatch.qp FinitePatch.smT FinitePatch.inc
open Positive.ResolutionAnalytic Positive.ResolutionGerms TopologicalSpace Positive.Whole
open scoped TensorProduct
namespace Positive.TheoremSix.Isolated.Positive51
open Normal46 FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
local notation "s₀" => Sp.pt (RingHom.id ℂ)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
    {hΓ : Γ ≤ realIsometries D.Q}
    {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} {period : J.obj.ratPt → Set (D.Domain b)}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}

open HypothesisCut
attribute [local instance] SelectedFrame.Restriction.top

/-- Forgetting the choice of basepoint commutes with passing from the full
frame to any of its realized finite quotients. -/
private theorem quotient_return {P : ImmersedPatch J}
    {K : ∀ x : P.patch.T.ratPt, LiftGerm (Flag (D.model b)) x}
    (hΓ : Γ ≤ realIsometries D.Q) :
    letI := D.flagAction b Γ hΓ
    letI := finiteDimensional_real b
    ∀ (F : SelectedFrame (J₀ := openComplex P.patch) Γ W K (𝟙 (openComplex P.patch).obj) (onOpen P.patch))
      (u : F.Restriction) {m : FiniteImage (F.C.loopGroup u.b)}
      {A : SchFT ℂ} {τ : A ⟶ P.patch.O}, Realizes u.monodromy m τ →
      ∃ hp : IsCoveringMap (τ.pt : A.ratPt → P.patch.O.ratPt),
        ∀ {x : P.patch.O.ratPt} (γ : FundamentalGroup P.patch.O.ratPt x),
          F.B.FixedLoop F.C.covering F.C.laws γ.toPath → ∀ z, hp.monodromy γ.toPath z = z := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  intro F u m A τ real
  have := ret_ratPt_connected P.patch.O
  have := ret_ratPt_locallyPathConnected P.patch.O
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := P.patch.O.ratPt)
  obtain ⟨hp,⟨B⟩⟩ := real.2.2.2
  refine ⟨hp,?_⟩
  intro x γ fix
  let p := PathConnectedSpace.somePath (show P.patch.O.ratPt from u.o) x
  let δ := (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm γ
  have trivial : u.monodromy δ = 1 := by
    apply (u.comparison.restriction_eq_one F.C.deck F.C.equivariant F.C.covering F.C.laws
      u.hv u.chains u.x δ).mpr
    apply (Window.monodromy_change u.hv p γ).mpr
    exact (F.B.fixedLoop_iff F.C.covering F.C.laws u.hv u.comparison _).mp fix
  apply (Window.monodromy_change hp p γ).mp
  intro z
  obtain ⟨w,rfl⟩ := B.coord.surjective z
  change hp.monodromyPerm u.o δ (B.coord w) = B.coord w
  rw [B.follow,trivial,map_one,one_mul]

/-- The cover with a general-type target is chosen *before* the smooth
test. Local loop triviality holds simultaneously for all its sheets, with
no condition at all on the fibres of the map out of that smooth test. -/
theorem positive_sheet [IsAffine R.U]
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ d, (period ⁻¹' {d}).Finite) (ha : ∀ z, period (J.source z) = period (J.target z))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (P : ImmersedPatch J) (hd : topologicalKrullDim P.patch.O.X ≤ 2) :
    ∃ (A : SchFT ℂ) (τ : A ⟶ P.patch.O), IsFinite τ.hom ∧ Etale τ.hom ∧ Surjective τ.hom ∧
      OpenTarget A ∧ ∃ hp : IsCoveringMap (τ.pt : A.ratPt → P.patch.O.ratPt),
      ∀ {N : Scheme.{0}} {ρ : N ⟶ Sp ℂ} [Smooth ρ]
        (q : N ⟶ P.J.obj.X) (_ : q ≫ P.J.obj.π = ρ)
        {C : SchFT ℂ} (e : C ⟶ P.patch.T) [IsOpenImmersion e.hom]
        (j : C.X ⟶ N) (wj : j ≫ ρ = C.π) (_ : j ≫ q = (e ≫ P.patch.v).hom),
        ∀ y : ρ.An s₀, ∃ U : Set (ρ.An s₀), IsOpen U ∧ y ∈ U ∧
        ∀ {x : P.patch.T.ratPt} (p : Path x x), (∀ t, ∃ z : C.ratPt, e.pt z = p t ∧ j.an wj z ∈ U) →
          ∀ z, hp.monodromy (.mk (p.map (P.patch.g.continuous_pt s₀))) z = z := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  obtain ⟨K,F,eq,_,ok⟩ := window_quotient dim hr hi hf ha hl P hd
  obtain ⟨u⟩ := F.has_restriction
  obtain ⟨m,A,τ,real,target⟩ := ok u
  obtain ⟨hp,ret⟩ := quotient_return (P := P) hΓ F u real
  refine ⟨A,τ,real.1,real.2.1,real.2.2.1,target,hp,?_⟩
  intro N ρ _ q wq C e _ j wj sq y
  obtain ⟨U,ho,hy,fix⟩ := fixed_near_test dim hr hi hl P q wq e j wj sq F eq y
  refine ⟨U,ho,hy,?_⟩
  intro x p h
  have fe : F.B.base = (P.patch.g.pt : P.patch.T.ratPt → P.patch.O.ratPt) := F.base
  have go (g : P.patch.T.ratPt → P.patch.O.ratPt) (hg : Continuous g) (he : F.B.base = g) :
      ∀ z, hp.monodromy (.mk (p.map hg)) z = z := by
    subst g
    exact ret (FundamentalGroup.fromPath (.mk (p.map hg))) (fix p h)
  exact go _ _ fe

#print axioms positive_sheet
end Positive.TheoremSix.Isolated.Positive51
