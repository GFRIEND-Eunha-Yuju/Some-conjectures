import Q473.CountBridge.Uniform
import Q473.HeightBridge.StandardScheme

/-! # Height comparison on schemes with all rational sections -/

open AlgebraicGeometry CategoryTheory Module Q473.Height

namespace Q473.CountBridge

set_option backward.isDefEq.respectTransparency.types false

abbrev sectionFamily {k : Type} [Field k] {X : Scheme.{0}}
    (z : X ⟶ Spec (CommRingCat.of k)) :
    {a : Spec (CommRingCat.of k) ⟶ X // a ≫ z = 𝟙 _} → (Spec (CommRingCat.of k) ⟶ X) :=
  Subtype.val

theorem sectionPoints_eq_range {k : Type} [Field k] {X : Scheme.{0}}
    (z : X ⟶ Spec (CommRingCat.of k)) :
    sectionPoints z = Set.range (SchemePoints.point (sectionFamily z)) := by
  let : Subsingleton (Spec (CommRingCat.of k)) := ⟨fun _ _ =>
    (specOrderIsoPrimeSpectrum (CommRingCat.of k)).injective
      (Subsingleton.elim (α := PrimeSpectrum k) _ _)⟩
  ext p
  constructor
  · rintro ⟨a, ha, t, rfl⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    unfold SchemePoints.point
    exact congrArg (fun v => a v) (Subsingleton.elim _ t)
  · rintro ⟨a, rfl⟩
    exact ⟨a.val, a.property, _, rfl⟩

/-- Projective data on an integral separated scheme over a number field.
The indexing type of rational points is the full type of sections of z. -/
inductive schemeHeightTarget : ∀ (S X : Scheme.{0}), (X ⟶ S) → Prop where
  | ofProjective (k : Type) [Field k] [NumberField k]
    (X : Scheme.{0}) [IsIntegral X] [Nontrivial X]
    (z : X ⟶ Spec (CommRingCat.of k)) [IsSeparated z]
    (A I D : Type) [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
    [Fintype D] [Nonempty D]
    (U : X.Opens) [Nonempty U]
    [Algebra k Γ(X, U)] [Algebra k X.functionField] [CharZero X.functionField]
    [IsFractionRing Γ(X, U) X.functionField] [IsScalarTower k Γ(X, U) X.functionField]
    (hscalar : algebraMap k Γ(X, U) = (SchemePoints.sectionScalar z U).hom)
    (q : MvPolynomial D k →ₐ[k] Γ(X, U)) (hq : Function.Surjective q)
    (x : {a : Spec (CommRingCat.of k) ⟶ X // a ≫ z = 𝟙 _} → D → k)
    (f : A → I → X.functionField) (L : LineAtlas k X.functionField A)
    (basis : Basis I X.functionField Ω[X.functionField⁄ℚ])
    (determinant : ∀ a, L.J a = basis.det
      (fun j => (f a j)⁻¹ • KaehlerDifferential.D ℚ X.functionField (f a j)))
    (hx : ∀ p, x p ≠ 0)
    (inj : ∀ p q (c : k), c ≠ 0 → (∀ i, x p i = c * x q i) → p = q)
    (i₀ : D) (normalized : ∀ p, SchemePoints.point (sectionFamily z) p ∈ U → x p i₀ = 1)
    (chart_eval : ∀ p hp j, SchemePoints.spec (sectionFamily z) U p hp (q (MvPolynomial.X j)) =
      x p j / x p i₀)
    (frame : A → Basis I X.functionField Ω[X.functionField⁄ℚ])
    (differentials : ∀ a i, KaehlerDifferential.D ℚ X.functionField (f a i) = frame a i)
    (hyper : ∀ j, algebraMap Γ(X, U) X.functionField (q (MvPolynomial.X j)) ∈ L.Hyper)
    (σ : ↥L.Hyper) (hσ : σ.val ≠ 0)
    [∀ m, FiniteDimensional k ↥(L.V m)]
    (n : ℕ) (c C : ℝ) (hc : 0 < c)
    (big : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
      c * (m : ℝ) ^ (n + 1) ≤ Module.finrank k ↥(L.V m))
    (hyperplane : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (Module.finrank k (L.W σ m) : ℝ) ≤ C * (m : ℝ) ^ n)
    (equations : Ideal (MvPolynomial D k)) (Q : A → MvPolynomial D k)
    (d : A → ℕ) (hQ : ∀ a, (Q a).IsHomogeneous (d a))
    (hvanish : ∀ p (c : k) g, g ∈ equations → MvPolynomial.eval (c • x p) g = 0)
    (hcover : ∀ i, MvPolynomial.X i ∈ (equations ⊔ Ideal.span (Set.range Q)).radical)
    (present : ∀ a (w : L.chart a), ∃ (r : ℕ) (N : MvPolynomial D k),
      N.IsHomogeneous (d a * r) ∧ ∀ p, MvPolynomial.eval (x p) (Q a) ≠ 0 →
        w.val ∈ SchemePoints.R (sectionFamily z) p ∧
        residueEval (SchemePoints.R (sectionFamily z)) (SchemePoints.φ (sectionFamily z)) w.val p =
          MvPolynomial.eval (x p) N / MvPolynomial.eval (x p) (Q a) ^ r)
    (units : ∀ a i, f a i ∈ L.chart a ∧ (f a i)⁻¹ ∈ L.chart a) :
    schemeHeightTarget _ X z

set_option maxHeartbeats 600000 in
theorem langFor_schemeHeight
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData)) :
    LangFor schemeHeightTarget := by
  intro S Z z h
  cases h with
  | @ofProjective k _ _ X _ _ z _ A I D _ _ _ _ _ _ U _ _ _ _ _ _ hscalar q hq
      x f L basis determinant hx inj i₀ normalized chart_eval frame differentials hyper
      σ hσ _ n c C hc big hyperplane equations Q d hQ hvanish hcover present units =>
    rw [sectionPoints_eq_range z]
    exact not_dense_of_standard_projective_scheme z (sectionFamily z) (fun p => p.property)
      U hscalar q hq external x f L basis determinant hx inj i₀ normalized chart_eval
      frame differentials hyper σ hσ n hc big hyperplane equations Q d hQ hvanish hcover present units

theorem bounded_degree_of_schemeHeight
    {k : Type} [Field k] [NumberField k] {Y : Scheme.{0}}
    (y : Y ⟶ ptSpec k) (D : ℕ)
    {admissible : Problem k → Prop}
    (models : HasEligibleWeilModels y D admissible)
    (geometry : HasStratifications admissible schemeHeightTarget)
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData)) :
    ∃ C : ℕ, ∀ (L : Type) [Field L] [Algebra k L] [FiniteDimensional k L],
      Module.finrank k L ≤ D → PointBound (FieldPoints y L) C :=
  bounded_degree_of_geometry y D models geometry (langFor_schemeHeight external)

end Q473.CountBridge
