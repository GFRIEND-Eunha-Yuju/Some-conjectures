import Q473.HeightBridge.ChartDomain

/-! The scalar equations at a rational point use the given structure morphism. -/

open AlgebraicGeometry CategoryTheory
namespace Q473.Height

set_option backward.isDefEq.respectTransparency.types false

theorem chartAlgebra_fixed {k : Type} [Field k] {Y : Scheme.{0}} {P : Type}
    (z : Y ⟶ Spec (CommRingCat.of k)) (r : P → (Spec (CommRingCat.of k) ⟶ Y))
    (hr : ∀ p, r p ≫ z = 𝟙 _) (U : Y.Opens) (p : P) (hp : SchemePoints.point r p ∈ U)
    (c : k) : letI := ChartDomain.chartAlgebra z U
              SchemePoints.spec r U p hp (algebraMap k _ c) = c := by
  letI := ChartDomain.chartAlgebra z U
  exact (SchemePoints.specAlg r z hr U rfl p hp).commutes c

end Q473.Height
