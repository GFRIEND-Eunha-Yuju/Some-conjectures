import Q473.DepthBridge.NaturalColeman
import Q473.DepthBridge.GeometricKernel
import Q473.DepthBridge.UniversalSection

/-! Evaluation identifies ground-field endomorphisms with invariant
geometric endomorphisms. No uniformisation or isogeny theorem is needed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.ModelBridge
namespace Q473.DepthBridge

open GeometricDescent
variable {K : Type} [Field K] [CharZero K] (A : AbelianVariety K)

theorem naturalToFixed_bijective : Function.Bijective (naturalToFixed A) := by
  constructor
  · intro f g h
    exact endPoints_injective A (congrArg Subtype.val h)
  · intro a
    obtain ⟨F,hF⟩ := (show IsGeometricEnd A a.val from a.property.1)
    obtain ⟨u,hu⟩ := descend F (invariant_of_fixed F a hF)
    obtain ⟨e,he⟩ := realizes F u hu
    exact ⟨e, Subtype.ext (he.trans hF)⟩

def naturalFixedRingEquiv : A.NaturalEnd ≃+* ↥(fixedEndRing A ⊥) :=
  naturalFixedEquiv A (naturalToFixed_bijective A)

@[simp] theorem naturalFixedRingEquiv_val (e : A.NaturalEnd) :
    (naturalFixedRingEquiv A e).val = A.endPoints e := rfl

theorem naturalColeman_of_product (coleman : ProductColeman) : NaturalColeman :=
  naturalColeman_of_equiv (fun A => ⟨naturalFixedRingEquiv A⟩) coleman

theorem naturalColeman_iff_product : NaturalColeman ↔ ProductColeman :=
  ⟨productColeman_of_natural (fun A => ⟨naturalFixedRingEquiv A⟩), naturalColeman_of_product⟩

end Q473.DepthBridge
