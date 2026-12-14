import Q473.Variety.HomologyAction
import Q473.DepthBridge.ActualFamily

noncomputable section
namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge

def IntegralComparison : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), HasIntegralTorusAction A

theorem IntegralComparison.complex (c : IntegralComparison)
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) :
    ∃ ι : AlgebraicClosure K →+* ℂ,
      Nonempty (A.ComplexPoints ι ≃+ (Fin (2*A.dim) → Additive Circle)) := by
  obtain ⟨ι, e, _⟩ := c A
  exact ⟨ι, ⟨e⟩⟩

theorem IntegralComparison.actions (c : IntegralComparison) : IntegralProductActions :=
  fun A => (c A).faithful
end Q473.Main
