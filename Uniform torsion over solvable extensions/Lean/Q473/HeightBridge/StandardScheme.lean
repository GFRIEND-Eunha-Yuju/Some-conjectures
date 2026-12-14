import Q473.HeightBridge.OpenBudget
import Q473.HeightBridge.GeneratedHeight
import Q473.HeightBridge.AffineEvaluation
import Q473.HeightBridge.AffineScheme

open AlgebraicGeometry CategoryTheory Module

namespace Q473.Height

variable {P k A I D : Type} [Field k] [NumberField k]
    [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
    [Fintype D] [Nonempty D]

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000 in
/-- A separated integral scheme over a number field with a projective chart,
canonical and hyperplane frames, and homogeneous standard-open presentations.
The height comparison uses the relative Jacobian theorem as an input. -/
theorem not_dense_of_standard_projective_scheme
    {X : Scheme.{0}} [IsIntegral X] [Nontrivial X]
    (base : X ⟶ Spec (CommRingCat.of k)) [IsSeparated base]
    (rational : P → (Spec (CommRingCat.of k) ⟶ X))
    (hbase : ∀ p, rational p ≫ base = 𝟙 _)
    (U : X.Opens) [Nonempty U]
    [Algebra k Γ(X, U)] [Algebra k X.functionField] [CharZero X.functionField]
    [IsFractionRing Γ(X, U) X.functionField] [IsScalarTower k Γ(X, U) X.functionField]
    (hscalar : algebraMap k Γ(X, U) = (SchemePoints.sectionScalar base U).hom)
    (q : MvPolynomial D k →ₐ[k] Γ(X, U)) (hq : Function.Surjective q)
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData))
    (x : P → D → k)
    (f : A → I → X.functionField) (L : LineAtlas k X.functionField A)
    (basis : Basis I X.functionField Ω[X.functionField⁄ℚ])
    (determinant : ∀ a, L.J a = basis.det
      (fun j => (f a j)⁻¹ • KaehlerDifferential.D ℚ X.functionField (f a j)))
    (hx : ∀ p, x p ≠ 0)
    (inj : ∀ p q (c : k), c ≠ 0 → (∀ i, x p i = c * x q i) → p = q)
    (i₀ : D) (normalized : ∀ p, SchemePoints.point rational p ∈ U → x p i₀ = 1)
    (chart_eval : ∀ p hp j, SchemePoints.spec rational U p hp (q (MvPolynomial.X j)) =
      x p j / x p i₀)
    (frame : A → Basis I X.functionField Ω[X.functionField⁄ℚ])
    (differentials : ∀ a i, KaehlerDifferential.D ℚ X.functionField (f a i) = frame a i)
    (hyper : ∀ j, algebraMap Γ(X, U) X.functionField (q (MvPolynomial.X j)) ∈ L.Hyper)
    (σ : ↥L.Hyper) (hσ : σ.val ≠ 0)
    [∀ m, FiniteDimensional k ↥(L.V m)]
    (n : ℕ) {c C : ℝ} (hc : 0 < c)
    (big : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
      c * (m : ℝ) ^ (n + 1) ≤ Module.finrank k ↥(L.V m))
    (hyperplane : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (Module.finrank k (L.W σ m) : ℝ) ≤ C * (m : ℝ) ^ n)
    (equations : Ideal (MvPolynomial D k)) (Q : A → MvPolynomial D k)
    (d : A → ℕ) (hQ : ∀ a, (Q a).IsHomogeneous (d a))
    (hvanish : ∀ p (c : k) g, g ∈ equations → MvPolynomial.eval (c • x p) g = 0)
    (hcover : ∀ i, MvPolynomial.X i ∈ (equations ⊔ Ideal.span (Set.range Q)).radical)
    (present : ∀ a (z : L.chart a), ∃ (r : ℕ) (N : MvPolynomial D k),
      N.IsHomogeneous (d a * r) ∧ ∀ p, MvPolynomial.eval (x p) (Q a) ≠ 0 →
        z.val ∈ SchemePoints.R rational p ∧
        residueEval (SchemePoints.R rational) (SchemePoints.φ rational) z.val p =
          MvPolynomial.eval (x p) N / MvPolynomial.eval (x p) (Q a) ^ r)
    (units : ∀ a i, f a i ∈ L.chart a ∧ (f a i)⁻¹ ∈ L.chart a) :
    ¬ DenseRange (SchemePoints.point rational) := by
  letI : Algebra.FiniteType k Γ(X, U) := affine_chart_finiteType q hq
  have hn : (U : Set X).Nonempty := by
    obtain ⟨u⟩ := ‹Nonempty U›
    exact ⟨u.val, u.property⟩
  exact not_dense_standard_opens Γ(X, U) external x
    (SchemePoints.R rational) (SchemePoints.φ rational) f L basis determinant
    (SchemePoints.point rational) (SchemePoints.closedPoint_of_section rational base hbase)
    U.isOpen hn hx inj i₀ normalized
    (fun j => q (MvPolynomial.X j)) (affine_chart_generators q hq)
    (SchemePoints.specAlg rational base hbase U hscalar)
    (SchemePoints.eval_section rational U) chart_eval (SchemePoints.domain rational)
    frame differentials hyper σ hσ n hc big hyperplane equations Q d hQ hvanish hcover present units

end Q473.Height
