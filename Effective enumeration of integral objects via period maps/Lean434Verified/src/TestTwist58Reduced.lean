import TestTwist58Kernel
import TestKltGeometry44Tower
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Filter Function Set Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.QC
open OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 3000000
namespace Q478.Twist58
variable {X Y Z W : Scheme.{0}}

/-! The reduction of the closed union of the changed prime divisors.
Projectivity here follows from projectivity over the base and the point
condition, not from projectivity of the whole ambient complex variety. -/
open Scheme.IdealSheafData Positive.PathGeneration.AtlasReduction
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase Q478.Wall58 Q478.Discrepancy56

variable (D C : WeilDivisor X)

def changed : TopologicalSpace.Closeds X :=
  ⟨closure {x | ∃ E : PrimeDivisor X, E.1 = x ∧ D E ≠ C E},isClosed_closure⟩

abbrev difference := red (vanishingIdeal (changed D C)).subscheme

abbrev embed : difference D C ⟶ X :=
  ι _ ≫ (vanishingIdeal (changed D C)).subschemeι

lemma difference_reduced : AlgebraicGeometry.IsReduced (difference D C) := inferInstance

lemma range_embed : range (embed D C) = (changed D C : Set X) := by
  let I := vanishingIdeal (changed D C)
  change range (I.subschemeι ∘ ι _) = _
  rw [range_comp,range_ι,image_univ,I.range_subschemeι,coe_support_vanishingIdeal]

lemma step_embed (step : ∀ E, D E = C E ∨ D E = C E + 1) (E : PrimeDivisor X) :
    D E = C E ∨ (D E = C E + 1 ∧ E.1 ∈ range (embed D C)) := by
  by_cases h : D E = C E
  · exact Or.inl h
  rw [range_embed]
  exact Or.inr ⟨(step E).resolve_left h, subset_closure ⟨E,rfl,h⟩⟩

lemma difference_projective (g : X ⟶ Y) [IsProjective g] (π : Y ⟶ Sp ℂ) [LocallyOfFiniteType π]
    (x : Y) (hx : IsClosed ({x} : Set Y))
    (hv : ∀ E : PrimeDivisor X, D E ≠ C E → g E.1 = x) :
    IsProjective (embed D C ≫ g ≫ π) := by
  let t := pointOfClosedPoint π x hx
  have ht : t ≫ π = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion t := isClosedImmersion_of_comp_eq_id _ _ ht
  let j := pullback.fst g t
  let q := pullback.snd g t
  have hj : IsProjective (j ≫ g ≫ π) := by
    rw [← Category.assoc,show j ≫ g = q ≫ t from pullback.condition,Category.assoc,ht,Category.comp_id]
    infer_instance
  let I := vanishingIdeal (changed D C)
  have hI : j.ker ≤ I.subschemeι.ker := by
    rw [ker_subschemeι,← le_support_iff_le_vanishingIdeal]
    change (changed D C : Set X) ⊆ (j.ker.support : Set X)
    rw [Scheme.Hom.support_ker]
    apply closure_mono
    rintro _ ⟨E,rfl,h⟩
    rw [show j = pullback.fst g t from rfl,Scheme.Pullback.range_fst]
    exact ⟨Classical.arbitrary _,(pointOfClosedPoint_apply π x hx _).trans (hv E h).symm⟩
  let k := IsClosedImmersion.lift j I.subschemeι hI
  have hk : k ≫ j = I.subschemeι := IsClosedImmersion.lift_fac ..
  have : IsClosedImmersion (k ≫ j) := by rw [hk]; infer_instance
  have := IsClosedImmersion.of_comp k j
  have := IsProjective.of_isClosedImmersion k
  have := IsProjective.of_isClosedImmersion (ι I.subscheme)
  change IsProjective ((ι I.subscheme ≫ I.subschemeι) ≫ g ≫ π)
  rw [← hk,Category.assoc,Category.assoc]
  exact IsProjective.comp _ _ (hg := IsProjective.comp _ _)

variable (V : ComplexVariety) (hn : V.IsNormal) (A B : WeilDivisor V.scheme)
  (h : ∀ E, B E ≤ A E)

theorem wall_on_difference (step : ∀ E, A E = B E ∨ A E = B E + 1) :
    ((embed A B).map𝒪.unitMod (wall V hn A B h)).IsPush :=
  wall_push V hn A B h _ (step_embed A B step)

theorem wall_degree [IsIntegral Z] (p : Z ⟶ V.scheme) [IsFinite p] [Etale p]
    (z : difference A B) : (pullback.fst (embed A B) p).finrank z = sheetDegree p :=
  sheet_baseChange p _ z

#print axioms difference_projective
#print axioms wall_on_difference
#print axioms wall_degree
end Q478.Twist58
