import Q473.HeightBridge.Main
import Q473.HeightBridge.Normalization
import Q473.HeightBridge.ActualPlaces
import Q473.HeightBridge.ScalarNorthcott
import Q473.HeightBridge.Northcott
import Q473.HeightBridge.Affine
open Filter Module
open scoped Topology

namespace Q473.Height

variable {P F k A I D : Type} [Field F] [CharZero F] [Field k] [NumberField k]
    [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
    [Fintype D] [Nonempty D]

/-- The affine chart is normalized at the zeroth coordinate. The local
places and their normalization are the canonical ones over a number field. -/
theorem not_dense_of_canonical
    (affine : Type) [CommRing affine] [Algebra k affine] [Algebra.FiniteType k affine]
    [Algebra affine F] [IsFractionRing affine F] [Algebra k F] [IsScalarTower k affine F]
    (generated : ∀ (K : Type) [Field K] [NumberField K] (x : Option Unit → K),
      (Set.range x).Finite →
      FieldPlaces.generatedHeight x = _root_.Height.logHeight x / Module.finrank ℚ K)
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData))
    (x : P → D → k) (R : P → Subring F) (φ : ∀ p, R p →+* k)
    (f : A → I → F) (J : A → F)
    (basis : Basis I F Ω[F⁄ℚ])
    (determinant : ∀ a, J a = basis.det
      (fun j => (f a j)⁻¹ • KaehlerDifferential.D ℚ F (f a j)))
    {X : Type} [TopologicalSpace X] [IrreducibleSpace X] [Nontrivial X]
    (point : P → X) (closedPoint : ∀ p, IsClosed ({point p} : Set X))
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty)
    (hx : ∀ p, x p ≠ 0)
    (inj : ∀ p q (c : k), c ≠ 0 → (∀ i, x p i = c * x q i) → p = q)
    (i₀ : D) (normalized : ∀ p, point p ∈ U → x p i₀ = 1)
    (generators : D → affine)
    (generate : Algebra.adjoin k (Set.range generators) = ⊤)
    (spec : ∀ p, point p ∈ U → affine →ₐ[k] k)
    (heval : ∀ p hp a, algebraMap affine F a ∈ R p ∧
      residueEval R φ (algebraMap affine F a) p = spec p hp a)
    (chart_eval : ∀ p hp j, spec p hp (generators j) = x p j / x p i₀)
    (domain : ∀ z : F, ∃ O : Set X, IsOpen O ∧ O.Nonempty ∧ ∀ p, point p ∈ O → z ∈ R p)
    (frame : A → Basis I F Ω[F⁄ℚ])
    (differentials : ∀ a i, KaehlerDifferential.D ℚ F (f a i) = frame a i)
    (V W T : ℕ → Type)
    [∀ m, AddCommGroup (V m)] [∀ m, Module k (V m)] [∀ m, FiniteDimensional k (V m)]
    [∀ m, AddCommGroup (W m)] [∀ m, Module k (W m)] [∀ m, FiniteDimensional k (W m)]
    [∀ m, AddCommGroup (T m)] [∀ m, Module k (T m)]
    (incl : ∀ m, T m →ₗ[k] V m) (restrict : ∀ m, V m →ₗ[k] W m)
    (exactness : ∀ m, LinearMap.range (incl m) = LinearMap.ker (restrict m))
    (n : ℕ) {c C : ℝ} (hc : 0 < c)
    (big : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
      c * (m : ℝ) ^ (n + 1) ≤ Module.finrank k (V m))
    (hyperplane : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (Module.finrank k (W m) : ℝ) ≤ C * (m : ℝ) ^ n)
    (scale : ∀ m, T m →ₗ[k] F) (injective : ∀ m, Function.Injective (scale m))
    (B : ∀ m, T m → Finset (canonicalPlaces k).Place)
    (model : ∀ m t u, u ∉ B m t → IntegralChartModel (fun p => point p ∈ U)
      ((canonicalPlaces k).abv u).toMonoidWithZeroHom
      (fun p a i => residueEval R φ (f a i) p)
      (fun p a j => residueEval R φ (scale m t * algebraMap affine F (generators j) / J a ^ m) p))
    (Y : (canonicalPlaces k).Place → Type*) [∀ u, TopologicalSpace (Y u)]
    (s : ∀ u, Set (Y u)) (hs : ∀ u, IsCompact (s u))
    (lift : ∀ u, P → Y u) (hlift : ∀ u p, point p ∈ U → lift u p ∈ s u)
    (valid : ∀ u, Y u → A → Prop)
    (ext : ∀ m, T m → ∀ u, Y u → A → D → ℝ)
    (hlocal : ∀ m t u, ∀ z ∈ s u, ∃ a, (∀ᶠ y in 𝓝 z, valid u y a) ∧
      ∀ j, ContinuousAt (fun y => ext m t u y a j) z)
    (hagrees : ∀ m t u p, point p ∈ U → ∀ a, valid u (lift u p) a →
      ∀ j, (canonicalPlaces k).abv u (residueEval R φ (scale m t * algebraMap affine F (generators j) / J a ^ m) p)
        = ext m t u (lift u p) a j) :
    ¬ DenseRange point := by
  obtain ⟨bad, closed, proper, regular, forms⟩ := projective_presentations
    affine x R φ point hU hne i₀ (fun p hp => (normalized p hp).trans_ne one_ne_zero)
    generators generate spec heval chart_eval domain
  have northcott := projective_northcott (canonicalPlaces k).abv (canonicalPlaces k).weight
    x hx inj (canonicalPlaces k).weight_nonneg (canonicalPlaces_unit k)
    (canonicalPlaces_product_formula k)
    (scalar_northcott k (canonicalPlaces k) (canonicalPlaces_localSum k))
  refine not_dense_of_big affine canonicalPlaces
    (relative_bound_of_generated canonicalPlaces generated canonicalPlaces_localSum external)
    x R φ (fun j => algebraMap affine F (generators j)) f J basis determinant
    point closedPoint northcott hU hne bad closed proper regular forms
    (canonicalPlaces_nonarchimedean k) (canonicalPlaces_unit k)
    (canonicalPlaces_product_formula k) hx ?_ frame differentials V W T incl restrict
    exactness n hc big hyperplane scale injective B model Y s hs lift hlift valid ext hlocal hagrees
  intro p hp j
  obtain ⟨hmem, h⟩ := heval p hp (generators j)
  refine ⟨hmem, ?_⟩
  rw [h, chart_eval, normalized p hp, div_one]

end Q473.Height
