import TestGrowth55Hypothesis
import TestEtale53Invariant

/-! A uniform consumer of §6.1 descent. The resolution, period, and group are
kept through the construction of the charts. The quotient-chart corollary
is a special case, not a characterization of klt. -/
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

section Given
variable {I : Scheme.{0}} {i : I ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ J.reduced.obj.π)} {p : P.Y ⟶ J.reduced.obj.X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {H : Data W}
    {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
    {hΓ : Γ ≤ realIsometries H.Q} {period : J.obj.ratPt → Set (H.Domain β)}

/-- The exact original period on the entire reduced atlas, not just
on the dense smooth open. No normality of local completions is assumed. -/
theorem projects [IsAffine R.U] (hn : nnNormal J.reduced.obj.X)
    (hp : P.Resolves i J.reduced.obj.π p) (hd : DenseRange i)
    (hf : ∀ c, (period ⁻¹' {c}).Finite) (ha : ∀ r, period (J.source r) = period (J.target r))
    (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ p.an hp.over))
    (hc : ExceptionalComparison i hp.over s₀) :
    ∃ L : H.Lifts.{0} β Γ hΓ J.reduced, Pure.Projects (J := J) period L := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : IsAffine (AtlasReduction.atlas R).U := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  have hi : Smooth (i ≫ J.reduced.obj.π) := by rw [← P.over]; infer_instance
  obtain ⟨_,_,he,hr⟩ := SliceEvaluation.removal J.reduced hi hd hn
  exact Pure.localCharts (J := J) hf ha hp hd hl he hr
    fun x hx ↦ ((exceptionalComparison_iff_fibre_loops hp hd).mp hc x hx).2
end Given

/-- An actual affine invariant ring chart at each singular point. -/
def InvariantCharts (J : ComplexAtlas R) : Prop :=
  letI : IsSFT J.reduced.obj.π := J.reduced.objFT
  ∀ x : J.reduced.obj.π.An s₀, x.val.support ∉ J.reduced.obj.π.smoothLocus →
    ∃ (G A : Type) (_ : Group G) (_ : Finite G) (_ : CommRing A) (_ : MulSemiringAction G A)
      (j : Sp (FixedPoints.subring A G) ⟶ J.reduced.obj.X), Etale j ∧ x.val.support ∈ range j ∧
        Smooth (quotientMap G A ≫ j ≫ J.reduced.obj.π)

/-- Given a normal quotient atlas, obtain Definition 1.2 on that same atlas. -/
theorem real_of_invariants [IsAffine R.U] (hn : nnNormal J.reduced.obj.X)
    (hc : InvariantCharts J) (h : SevenPeriod J) : Nonempty (RealLocalLift.{0} J) := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  cases h with
  | @resolved I i oi P p V _ _ _ W _ _ H β Γ _ hΓ period hp hd hf ha hl =>
    obtain ⟨L,_⟩ := projects (J := J) hn hp hd hf ha hl
      (Etale53.comparison_of_invariants hp hd hc)
    exact ⟨{W := W, V := V, b := β, datum := H, Γ := Γ, pres := hΓ, charts := L}⟩

#print axioms projects
#print axioms real_of_invariants
end Positive.TheoremSix.Descent56
