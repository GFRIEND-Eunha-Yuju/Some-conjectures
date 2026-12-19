import TestSeven56Resolution

noncomputable section
namespace Q478.TheoremSeven.Seven56
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Resolution Q478.Branch.Surface.Sections
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open Positive Positive.PlaceInput Positive.Active Positive.Active.RelativeDiagonal Positive.PathGeneration
open Positive.Output.AtlasComparison Positive.Output.StackTransport Positive.Whole.Seven44
open Seven53 Seven54 Seven55 Cone55
open scoped Classical TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 6500
open Q478.Twelve.LegendreProduct
open PolarizedOrbit (integralSp)
open Positive.TheoremSix
open Filter Topology OAI.NumberTheory.Transcendence.Analytic
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Divisorial

/-! The OAI model on the actual resolution. In particular there is *no*
existential quantifier over a possibly different resolution in the equality
case. The form may be changed without changing this prime or its centre. -/

def resolvedCone : BirationalModel placeVariety := by
  have : IsProper coneR := actual_resolutions.2.2.2.1
  exact overModel placeVariety coneR actual_resolutions.2.2.2.2.2 resolution_nnNormal
    actual_resolutions.2.1

def exceptionalPrime : PrimeDivisor resolvedCone.variety.scheme :=
  ⟨Exceptional.η,Exceptional.coheight_eta⟩

theorem exceptional_model : resolvedCone.morphism = coneR ∧
    resolvedCone.variety.structural = Glue.blowdown ≫ πX ∧
    Smooth resolvedCone.variety.structural ∧
    resolvedCone.morphism exceptionalPrime.1 = coneChart.hom (Index.f Exceptional.η) ∧
    Order.coheight (resolvedCone.morphism exceptionalPrime.1) = 2 := by
  refine ⟨rfl,coneR_over,?_,rfl,place_branch.2.2⟩
  change Smooth (coneR ≫ coneOpenJ.obj.π)
  rw [coneR_over]
  exact actual_resolutions.2.2.1

/-- Simultaneous equality for every compatible choice of both canonical
Weil divisors. Existence, including on the resolution, is part of the result. -/
theorem all_forms (ω : RationalTopForms placeVariety 3) (hω : ω ≠ 0) :
    (∃ (K : WeilDivisor placeVariety.scheme)
        (hQ : IsQCartier placeVariety.scheme (rationalize placeVariety.scheme K + 0)),
        IsLogCanonical placeVariety place_normal 3 ω K 0 hQ) ∧
    ∀ (K : WeilDivisor placeVariety.scheme), IsDivisorOfForm placeVariety 3 ω K →
      ∀ hQ : IsQCartier placeVariety.scheme (rationalize placeVariety.scheme K + 0),
        IsLogCanonical placeVariety place_normal 3 ω K 0 hQ ∧
        (∃ KY, IsDivisorOfForm resolvedCone.variety 3 (fieldPullback resolvedCone.fieldEquiv 3 ω) KY) ∧
        ∀ KY : WeilDivisor resolvedCone.variety.scheme,
          IsDivisorOfForm resolvedCone.variety 3 (fieldPullback resolvedCone.fieldEquiv 3 ω) KY →
          (KY exceptionalPrime : ℚ) - pullbackQCartier place_normal resolvedCone.morphism
            (rationalize placeVariety.scheme K + 0) hQ exceptionalPrime = -1 := by
  refine ⟨lc_every_form placeVariety place_normal coneChart.inv place_over.1 hω,?_⟩
  intro K hK hQ
  have hl := lc_of_divisor placeVariety place_normal coneChart.inv place_over.1 hK hQ
  obtain ⟨D,hD,_⟩ := hl.2.2 resolvedCone
  refine ⟨hl,⟨D,hD⟩,fun KY hy ↦ ?_⟩
  have := resolvedCone.proper
  have hh : resolvedCone.morphism ≫ coneChart.inv = Index.f := by
    rw [exceptional_model.1,coneR,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have hs := sharp_eq _ (birational_comp _ _ (model_birational resolvedCone)) hh
  exact (discrepancy_invariant placeVariety place_normal coneChart.inv place_over.1
    hK hQ resolvedCone hy exceptionalPrime).trans
    ((congrArg (fun k : ℤ ↦ (k : ℚ) / 2) hs).trans (by norm_num))

/-- This rules out choosing a different form to achieve strictness even when
one only tests the named resolution, not all birational models. -/
theorem no_strict_on_resolution :
    ¬ ∃ (ω : RationalTopForms placeVariety 3) (K : WeilDivisor placeVariety.scheme)
      (hQ : IsQCartier placeVariety.scheme (rationalize placeVariety.scheme K + 0))
      (KY : WeilDivisor resolvedCone.variety.scheme), IsDivisorOfForm placeVariety 3 ω K ∧
      IsDivisorOfForm resolvedCone.variety 3 (fieldPullback resolvedCone.fieldEquiv 3 ω) KY ∧
      ∀ E : PrimeDivisor resolvedCone.variety.scheme, (-1 : ℚ) < (KY E : ℚ) -
        pullbackQCartier place_normal resolvedCone.morphism (rationalize placeVariety.scheme K + 0) hQ E := by
  rintro ⟨ω,K,hQ,KY,hK,hy,ht⟩
  exact (ne_of_gt (ht exceptionalPrime)) (((all_forms ω hK.1).2 K hK hQ).2.2 KY hy)

end Q478.TheoremSeven.Seven56
end
