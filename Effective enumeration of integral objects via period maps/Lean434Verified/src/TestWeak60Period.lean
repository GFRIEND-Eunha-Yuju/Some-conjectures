import TestWeak60Resolution
import TestGrowth55Hypothesis

/-! Weak resolution hypothesis for the same period on the same affine atlas.
No fibre condition is imposed after pullback. In particular the given smooth
source need not be projective, quasi-projective, connected, or an SNC model. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Positive.Active Positive.PathGeneration Positive.TheoremSix
open FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading Positive.Whole.Seven44
open scoped Classical TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000
namespace Q478.Weak60

/-- The weak geometric input is relative birationality of the actual map to
`J.reduced.obj.X`, not just birationality of the abstract schemes. -/
inductive WeakPeriod {R : Atlas (Sp ℂ)} (J : ComplexAtlas R) : Prop where
  | resolved {Y : Scheme.{0}} {ρ : Y ⟶ Sp ℂ} [Smooth ρ]
      {p : Y ⟶ J.reduced.obj.X} [IsProper p]
      {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      {W : Type} [AddCommGroup W] [Module ℝ W] {H : Data W}
      {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
      {hΓ : Γ ≤ realIsometries H.Q} {period : J.obj.ratPt → Set (H.Domain β)}
      (hp : p ≫ J.reduced.obj.π = ρ) (hb : Scheme.BirationalOver p (𝟙 _))
      (hf : ∀ c, (period ⁻¹' {c}).Finite)
      (ha : ∀ u, period (J.source u) = period (J.target u))
      (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ p.an hp))

theorem WeakPeriod.toSeven {R : Atlas (Sp ℂ)} [IsAffine R.U] {J : ComplexAtlas R}
    (h : WeakPeriod J) : SevenPeriod J := by
  cases h with
  | @resolved Y ρ _ p _ V _ _ _ W _ _ H β Γ _ hΓ period hp hb hf ha hl =>
    have : IsAffine J.reduced.obj.X := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
    have : IsSFT J.reduced.obj.π := J.reduced.objFT
    have hs : Smooth (p ≫ J.reduced.obj.π) := hp.symm ▸ ‹Smooth ρ›
    obtain ⟨U,i,hi,hdi,M,a,hr⟩ := dominate J.reduced.obj.π p hb hs
    have hw : a ≫ ρ = M.π := by rw [← hp, ← Category.assoc, hr.over]
    have he : (a ≫ p).an (s := Sp.pt (RingHom.id ℂ)) hr.over = p.an hp ∘ a.an hw := by
      funext y
      apply Subtype.ext
      apply Scheme.pt.ext
      exact (Category.assoc y.val.hom a p).symm
    refine SevenPeriod.resolved (Γ := Γ) (hΓ := hΓ) (period := period) hr hdi hf ha ?_
    rw [he, ← Function.comp_assoc]
    exact Isolated.pull_pure a hw hl

#check @WeakPeriod.resolved
#check @WeakPeriod.toSeven
#print axioms WeakPeriod.toSeven
end Q478.Weak60
end
