import Q473.ModelBridge.Actual
import Q473.PrimeBridge.Homology

/-! Finite freeness of the endomorphism order over the base field. -/

namespace Q473.DepthBridge

open Q473.ModelBridge Q473.Variety Q473.PrimeBridge

/-- Restrict the faithful integral homology action to the base-field order. -/
theorem baseOrder_free_finite {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    {H : Type} [AddCommGroup H] [Module.Free ℤ H] [Module.Finite ℤ H]
    (ρ : ↥(geometricEndRing A) →+* Module.End ℤ H) (hf : Function.Injective ρ) :
    Module.Free ℤ ↥(fixedEndRing A ⊥) ∧ Module.Finite ℤ ↥(fixedEndRing A ⊥) := by
  have hle : fixedEndRing A ⊥ ≤ geometricEndRing A := by
    intro f h
    exact h.1
  apply endomorphismOrder_free_finite (ρ.comp (Subring.inclusion hle))
  intro f g h
  exact Subtype.ext (congrArg (fun x : ↥(geometricEndRing A) => x.val) (hf h))

end Q473.DepthBridge
