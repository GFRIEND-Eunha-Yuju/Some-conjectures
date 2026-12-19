import TestDescent56
import TestNormal50Prime
import TestKlt50Smooth

/-! A failed flag on the base can be detected using a finite quotient of
π₁ of the *given* resolution. There is no dimension bound, isolated-locus
condition, change of marking or change of the acting group. -/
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
section Given
variable {I : Scheme.{0}} {i : I ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ J.reduced.obj.π)} {p : P.Y ⟶ J.reduced.obj.X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {H : Data W}
    {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
    {hΓ : Γ ≤ realIsometries H.Q} {period : J.obj.ratPt → Set (H.Domain β)}
/-- Even for a noncanonical resolution, a failed germ forces a singular
centre, outside the isomorphism open, and a nontrivial finite image of
the exceptional loops at *each* basepoint. -/
theorem finite_obstruction [IsAffine R.U] (hn : nnNormal J.reduced.obj.X)
    (hp : P.Resolves i J.reduced.obj.π p) (hd : DenseRange i)
    (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ p.an hp.over))
    {x : J.reduced.obj.ratPt} (no : letI := H.flagAction β Γ hΓ
      ¬ AtFlag (I := J.reduced) Γ (fun y ↦ Subtype.val '' period (J.objPoints y)) x) :
    x.val.support ∉ J.reduced.obj.π.smoothLocus ∧ x.val.support ∉ range i ∧
      ∀ a : ↥(p.an hp.over ⁻¹' {x}),
        ∃ (Q : FiniteImage (FundamentalGroup (P.π.An s₀) a.val))
          (γ : FundamentalGroup ↥(p.an hp.over ⁻¹' {x}) a), restricted a Q γ ≠ 1 := by
  let := H.flagAction β Γ hΓ
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : IsAffine (AtlasReduction.atlas R).U := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  let M := asOpen P
  have hm : M.Resolves i.opensRange.ι J.reduced.obj.π p := resolves_asOpen P hp
  have dense : DenseRange i.opensRange.ι := by rw [DenseRange,i.opensRange.range_ι]; exact hd
  let F : ∀ z, Representative H β Γ hΓ ((period ∘ J.objPoints) ∘ p.an hp.over) z :=
    fun z ↦ Classical.choice (NodeCharts.representative hl.flags z)
  have fail := mt (atFlag_iff_liftsLoops (I := J.reduced) (obs := period ∘ J.objPoints)
    hn hm dense F x).mpr no
  have bad : ¬ VanishingLoops (p.an hp.over ⁻¹' {x}) :=
    fun h ↦ fail (NodeCharts.liftsLoops_of_vanishing F h)
  refine ⟨fun hx ↦ bad (Comparison50.smooth_fibre hp hd x hx).2,
    fun hx ↦ bad (loops_on_open hp hd hx), ?_⟩
  intro a
  have := IsQuasiProjective.isSeparated P.π
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have : IsSFT P.π := ⟨⟩
  let Y : SchFT ℂ := ⟨P.Y,P.π⟩
  have : Group.FG (FundamentalGroup (P.π.An s₀) a.val) :=
    Positive.Active.Deng.TensorMonodromy.smooth_pi1_fg (O := Y) a.val
  exact detected_loop F fail a

#print axioms finite_obstruction
end Given
end Positive.TheoremSix.Descent56
