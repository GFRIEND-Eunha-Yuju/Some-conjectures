import TestComponent52Lower
import SevenJointNormal

/-! # §7: sharp lower bounds and the same threefold which attains three
Keep the arithmetic model, its actual complex fibre and its actual blowdown.
The map on that blowdown has an uncountable fibre at the branch value. -/
noncomputable section
namespace Q478.TheoremSeven
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Sections Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open Q478.Twelve.LegendreProduct Positive Positive.Whole.Seven44
open ComplexFibre (D)
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe u v

/-- The stack lower bound is paired with a concrete scheme witness, including
its normality on both the arithmetic and analytic comparison sides. -/
def ThreefoldWitness : Prop :=
    JointNormal ∧ nnNormal (Sp D) ∧ topologicalKrullDim (Sp D) = 3 ∧
    {p : Sp ℚ ⟶ Sp QuotientRing | p ≫ Spec.algebraMap Ground QuotientRing =
      Spec.algebraMap Ground ℚ ∧ ∃ e : Sp Ground ⟶ Sp QuotientRing,
        e ≫ Spec.algebraMap Ground QuotientRing = 𝟙 _ ∧ Spec.algebraMap Ground ℚ ≫ e = p}.Infinite ∧
    Continuous PeriodJoint.siegel ∧ (∀ q, {x | PeriodJoint.siegel x = q}.Finite) ∧
    (∀ y, Horizontal (PeriodJoint.siegel ∘ PeriodJoint.down) y) ∧
    (∃ p, PeriodJoint.Extends p ∧ ¬ Lift PeriodJoint.siegel (PeriodJoint.complexify p)) ∧
    ¬ {z : PeriodJoint.ZAn | PeriodJoint.siegel (PeriodJoint.down z) =
        PeriodJoint.siegel ComplexFibre.branchPoint}.Countable

theorem threefold_witness : ThreefoldWitness := by
  have h := theorem_7_1_joint_normal
  obtain ⟨hc,hf,hh,ho⟩ := two_failures_of_lifting.2
  refine ⟨h,h.normal,?_,infinite_extending_sections.2,hc,hf,hh,ho,?_⟩
  · change topologicalKrullDim (PrimeSpectrum D) = 3
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact (theorem_7_1_explicit.2.2.1 ℂ).2.2
  · exact (h.contracted _).mpr ⟨ComplexFibre.branchPoint,rfl,(h.curves _).1.mp h.branch.1⟩

theorem normal_minimality : NormalLowerBound.{u,v} ∧ ThreefoldWitness :=
  ⟨normal_lower_bound,threefold_witness⟩

theorem dimension_minimality : (ReducedLowerBound.{u,v} ∧ SurfaceWitness) ∧
    (NormalLowerBound.{u,v} ∧ ThreefoldWitness) := ⟨reduced_minimality,normal_minimality⟩

#print axioms threefold_witness
#print axioms normal_minimality
#print axioms dimension_minimality
end Q478.TheoremSeven
end
