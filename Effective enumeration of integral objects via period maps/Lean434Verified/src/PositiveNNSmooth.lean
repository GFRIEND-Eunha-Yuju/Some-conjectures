import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import Mathlib.Analysis.Complex.Basic

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.LineBundle OAI.NumberTheory.Vojta.Geometry

namespace Positive
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false

theorem nn_smooth_sections {U : Scheme.{0}} [IsIntegral U]
    (p : U ⟶ Spec (CommRingCat.of ℂ)) [Smooth p] :
    IsIntegrallyClosed Γ(U, ⊤) := by
  letI : Nonempty (⊤ : U.Opens) := ⟨⟨genericPoint U, trivial⟩⟩
  have : FaithfulSMul Γ(U, ⊤) U.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (U.germToFunctionField_injective ⊤)
  suffices IsIntegrallyClosedIn Γ(U, ⊤) U.functionField from
    IsIntegrallyClosed.of_isIntegrallyClosedIn Γ(U, ⊤) U.functionField
  refine isIntegrallyClosedIn_iff.mpr ⟨U.germToFunctionField_injective ⊤, ?_⟩
  intro f hf
  have hr : ∀ x : U, (1 : U.Line).Regular x (show U.Fn from f) := by
    intro x
    apply regular_one.mpr
    let y : (⊤ : U.Opens) := ⟨x, trivial⟩
    letI : Algebra Γ(U, ⊤) (U.presheaf.stalk x) := U.presheaf.algebra_section_stalk y
    haveI : IsScalarTower Γ(U, ⊤) (U.presheaf.stalk x) U.functionField :=
      functionField_isScalarTower U ⊤ y
    have hn : IsIntegrallyClosed (U.presheaf.stalk x) := normal_of_smooth p x
    exact (isIntegrallyClosed_iff U.functionField).mp hn hf.tower_top
  obtain ⟨s, hs, he⟩ := regular_everywhere_iff.mp hr
  have h : U.RegOn (⊤ : U.Opens) s := fun x _ => U.regAt_𝒪.mp (hs x)
  refine ⟨h.sectionOf, ?_⟩
  change U.germOs ⊤ (genericPoint U) trivial h.sectionOf = f
  rw [h.germOs_sectionOf]
  exact he

end Positive

