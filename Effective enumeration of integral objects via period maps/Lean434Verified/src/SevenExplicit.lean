import ArithmeticSevenJoint

/-! # Theorem 7.1 on the explicit witnesses, with the quantifiers exposed

Normality is over the arithmetic base. The bicanonical and log discrepancy
calculation, just as in the paper, is on the complex threefold. Rational
points here are actual morphisms from Spec Q, not marked lifts or orbits. -/
noncomputable section
namespace Q478.TheoremSeven
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Analytic
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Crossing
open Q478.Branch.Surface.Resolution Q478.Branch.Surface.Sections
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open Q478.Twelve.LegendreProduct Q478.Hodge.HodgeGrading
open scoped TensorProduct
open ComplexFibre (D)
open Divisorial
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4800

/-- In either arithmetical model the rational points extending to a section
form an infinite set. The structure-map equation is part of each assertion. -/
theorem infinite_extending_sections :
    {p : Sp ℚ ⟶ XSpec Ground | p ≫ pX Ground = Spec.algebraMap Ground ℚ ∧
      ∃ e : Sp Ground ⟶ XSpec Ground, e ≫ pX Ground = 𝟙 _ ∧
        Spec.algebraMap Ground ℚ ≫ e = p}.Infinite ∧
    {p : Sp ℚ ⟶ Sp QuotientRing | p ≫ Spec.algebraMap Ground QuotientRing =
      Spec.algebraMap Ground ℚ ∧ ∃ e : Sp Ground ⟶ Sp QuotientRing,
        e ≫ Spec.algebraMap Ground QuotientRing = 𝟙 _ ∧ Spec.algebraMap Ground ℚ ≫ e = p}.Infinite := by
  constructor
  · apply (Set.infinite_range_of_injective common_sequence.1).mono
    rintro _ ⟨n,rfl⟩
    exact surface_extends _
  · apply (Set.infinite_range_of_injective common_sequence.2.1).mono
    rintro _ ⟨n,rfl⟩
    obtain ⟨e,he,hp⟩ := PeriodJoint.extends_unit (PeriodJoint.power n)
    refine ⟨?_,e,he,hp⟩
    change PeriodJoint.genericAt (PeriodJoint.power n) ≫ Spec.algebraMap sixthRing QuotientRing = Spec.algebraMap sixthRing ℚ
    rw [← hp, Category.assoc, he, Category.comp_id]

/-- Both failures are local failures of the original maps, not just of a
single global choice of marking. On the resolutions the lifts are horizontal.
The two obstructions are themselves complexifications of integral sections. -/
theorem two_failures_of_lifting :
    (Continuous Joint.siegel ∧ (∀ q, {x | Joint.siegel x = q}.Finite) ∧
      (∀ y, Horizontal (Joint.siegel ∘ Fibre.normalize) y) ∧
      (∀ q, {y | Joint.siegel (Fibre.normalize y) = q}.Finite) ∧
      ∃ p, Joint.Extends p ∧ ¬ Lift Joint.siegel (Joint.complexify p)) ∧
    (Continuous PeriodJoint.siegel ∧ (∀ q, {x | PeriodJoint.siegel x = q}.Finite) ∧
      (∀ y, Horizontal (PeriodJoint.siegel ∘ PeriodJoint.down) y) ∧
      ∃ p, PeriodJoint.Extends p ∧ ¬ Lift PeriodJoint.siegel (PeriodJoint.complexify p)) := by
  exact ⟨⟨surface_period.continuous, surface_period.finite, surface_period.resolved,
    theorem_7_1.finiteResolved, _, surface_extends _, surface_period.obstructed⟩,
    cone_period.continuous, cone_period.finite, cone_period.resolved,
    _, PeriodJoint.extends_unit _, cone_period.obstructed⟩

/-- Theorem 7.1, instantiated by the two concrete affine schemes. The named
resolution maps are the ones used to define the analytic composites. The
inequality is over *all* smooth birational models, not just the displayed one. -/
theorem theorem_7_1_explicit :
    (IsDomain (XRing Ground) ∧ ¬ IsIntegrallyClosed (XRing Ground) ∧
      (constX Ground).FaithfullyFlat ∧ (constX Ground).FinitePresentation) ∧
    (IsDomain QuotientRing ∧ IsIntegrallyClosed QuotientRing ∧
      (algebraMap Ground QuotientRing).FaithfullyFlat ∧
      (algebraMap Ground QuotientRing).FinitePresentation) ∧
    (∀ (K : Type) [Field K] [Algebra Ground K],
      IsPullback (Sp.map (Fibre.changeX (algebraMap Ground K))) (pX K) (pX Ground)
        (Sp.map (algebraMap Ground K)) ∧ ringKrullDim (XRing K) = 2 ∧
        ringKrullDim (K ⊗[Ground] QuotientRing) = 3) ∧
    {p | Joint.Extends p}.Infinite ∧ {p | PeriodJoint.Extends p}.Infinite ∧
    (∃ h : IsUnit (6 : ℂ), ResolutionFacts ℂ h) ∧
    IsPullback πX base (Spec.algebraMap Ground ℂ) (Spec.algebraMap Ground QuotientRing) ∧
    SmoothN (Glue.blowdown ≫ πX) 3 ∧ IsProper Glue.blowdown ∧ Surjective Glue.blowdown ∧
    Scheme.BirationalOver Glue.blowdown (𝟙 (Sp D)) ∧ IsIso (Glue.blowdown ∣_ Glue.away) ∧
    CanonicalFacts ∧
    (∀ {W : Scheme.{0}} (p : W ⟶ Sp D) [Smooth (p ≫ πX)]
      (hb : Scheme.BirationalOver p (𝟙 (Sp D))) (z : W), Order.coheight z = 1 →
      0 ≤ logDiscrepancy p (Singularity.model_threefold p hb) z) ∧
    (∀ q, {x | Joint.siegel x = q}.Finite) ∧
    (∀ q, {x | PeriodJoint.siegel x = q}.Finite) ∧
    (∀ y, Horizontal (Joint.siegel ∘ Fibre.normalize) y) ∧
    (∀ y, Horizontal (PeriodJoint.siegel ∘ PeriodJoint.down) y) ∧
    (∀ q, {y | Joint.siegel (Fibre.normalize y) = q}.Finite) ∧
    (∃ x, ¬ Lift Joint.siegel x) ∧ (∃ x, ¬ Lift PeriodJoint.siegel x) := by
  obtain ⟨hex,hdom,hcl,hlc⟩ := theorem_7_1_joint
  obtain ⟨hf,hf'⟩ := arithmetic_flat_presented
  obtain ⟨hs,ht⟩ := infinite_extending_sections
  obtain ⟨hpc,hsm,hpr,hsur,hbir,hi⟩ := hex.coneFibre
  refine ⟨⟨hex.surface.1.normalization.domain,hex.surface.2.1,hf⟩,⟨hdom,hcl,hf'⟩,?_,hs,
    ht.mono (fun _ h => h.2), (hex.surfaceFibres ℂ (algebraMap Ground ℂ)).2.2.2.2,
    hpc,hsm,hpr,hsur,hbir,hi,hex.canonical,?_,hex.surfacePeriod.finite,hex.conePeriod.finite,
    hex.surfacePeriod.resolved,hex.conePeriod.resolved,hex.finiteResolved,
    ⟨_,hex.surfacePeriod.obstructed⟩,⟨_,hex.conePeriod.obstructed⟩⟩
  · intro K _ _
    have h := hex.surfaceFibres K (algebraMap Ground K)
    exact ⟨h.1,h.2.2.1,hex.cone.2.2 K⟩
  · intro W p _ hb z hz
    exact (hlc p hb z hz).1

#print axioms infinite_extending_sections
#print axioms two_failures_of_lifting
#print axioms theorem_7_1_explicit
end Q478.TheoremSeven
end
