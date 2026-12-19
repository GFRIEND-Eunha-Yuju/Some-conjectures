import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import Mathlib.Analysis.Complex.Basic

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.LineBundle OAI.NumberTheory.Vojta.Geometry

namespace Positive
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false

theorem ret_sections {X Y : Scheme.{0}} [IsIntegral Y]
    (j : Y ⟶ X) [IsOpenImmersion j]
    (hn : ∀ x : X, IsDomain (X.Os x) ∧ IsIntegrallyClosed (X.Os x)) :
    IsIntegrallyClosed Γ(Y, ⊤) := by
  letI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  have : FaithfulSMul Γ(Y, ⊤) Y.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Y.germToFunctionField_injective ⊤)
  suffices IsIntegrallyClosedIn Γ(Y, ⊤) Y.functionField from
    IsIntegrallyClosed.of_isIntegrallyClosedIn Γ(Y, ⊤) Y.functionField
  refine isIntegrallyClosedIn_iff.mpr ⟨Y.germToFunctionField_injective ⊤, ?_⟩
  intro f hf
  have hr : ∀ x : Y, (1 : Y.Line).Regular x (show Y.Fn from f) := by
    intro x
    apply regular_one.mpr
    let y : (⊤ : Y.Opens) := ⟨x, trivial⟩
    letI : Algebra Γ(Y, ⊤) (Y.presheaf.stalk x) := Y.presheaf.algebra_section_stalk y
    haveI : IsScalarTower Γ(Y, ⊤) (Y.presheaf.stalk x) Y.functionField :=
      functionField_isScalarTower Y ⊤ y
    have hb : Function.Bijective (j.mapOs x) :=
      ConcreteCategory.bijective_of_isIso (j.stalkMap x)
    haveI : IsDomain (X.Os (j x)) := (hn (j x)).1
    haveI : IsIntegrallyClosed (X.Os (j x)) := (hn (j x)).2
    have hc : IsIntegrallyClosed (Y.presheaf.stalk x) :=
      IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective (j.mapOs x) hb)
    exact (isIntegrallyClosed_iff Y.functionField).mp hc hf.tower_top
  obtain ⟨s, hs, he⟩ := regular_everywhere_iff.mp hr
  have h : Y.RegOn (⊤ : Y.Opens) s := fun x _ => Y.regAt_𝒪.mp (hs x)
  refine ⟨h.sectionOf, ?_⟩
  change Y.germOs ⊤ (genericPoint Y) trivial h.sectionOf = f
  rw [h.germOs_sectionOf]
  exact he

end Positive


