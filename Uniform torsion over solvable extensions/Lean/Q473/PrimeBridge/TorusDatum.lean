import Q473.ModelBridge.Actual
import Q473.Variety.Exact

/-! A real torus together with the common integral homology coordinates. -/
namespace Q473.PrimeBridge

open Q473.Main Q473.ModelBridge

/-- The integer matrix acting on the uniformising torus is computed in the
chosen homology basis. No coordinates on finite layers are part of this datum. -/
structure TorusAction {g d : ℕ} (i : Member g d) {H : Type} [AddCommGroup H]
    (ρ : MemberOrder i →+* Module.End ℤ H) where
  embedding : AlgebraicClosure i.K →+* ℂ
  torus : i.variety.ComplexPoints embedding ≃+ (Fin (2*i.variety.dim) → Additive Circle)
  basis : H ≃ₗ[ℤ] (Fin (2*i.variety.dim) → ℤ)
  action : ∀ f : MemberOrder i, ∀ x : i.variety.Points, ∀ a,
    torus (i.variety.toComplex embedding (f.val x)) a =
      ∑ b, matrixAction ρ basis f a b • torus (i.variety.toComplex embedding x) b

end Q473.PrimeBridge
