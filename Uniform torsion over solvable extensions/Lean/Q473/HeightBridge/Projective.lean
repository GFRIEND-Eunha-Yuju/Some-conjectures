import Q473.HeightBridge.Canonical
import Q473.HeightBridge.CompactCharts
import Q473.HeightBridge.LineBundle
import Q473.HeightBridge.ProperModels

open Filter Module
open scoped Topology

namespace Q473.Height

variable {P F k A I D : Type} [Field F] [CharZero F] [Field k] [NumberField k]
    [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
    [Fintype D] [Nonempty D]

set_option maxHeartbeats 400000 in
/-- The affine chart is normalized at the zeroth coordinate. The local
places and their normalization are the canonical ones over a number field. -/
theorem not_dense_projective
    (affine : Type) [CommRing affine] [Algebra k affine] [Algebra.FiniteType k affine]
    [Algebra affine F] [IsFractionRing affine F] [Algebra k F] [IsScalarTower k affine F]
    (generated : ∀ (K : Type) [Field K] [NumberField K] (x : Option Unit → K),
      (Set.range x).Finite →
      FieldPlaces.generatedHeight x = _root_.Height.logHeight x / Module.finrank ℚ K)
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData))
    (x : P → D → k) (R : P → Subring F) (φ : ∀ p, R p →+* k)
    (f : A → I → F) (L : LineAtlas k F A)
    (basis : Basis I F Ω[F⁄ℚ])
    (determinant : ∀ a, L.J a = basis.det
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
    (hyper : ∀ j, algebraMap affine F (generators j) ∈ L.Hyper)
    (σ : ↥L.Hyper) (hσ : σ.val ≠ 0)
    [∀ m, FiniteDimensional k ↥(L.V m)]
    (n : ℕ) {c C : ℝ} (hc : 0 < c)
    (big : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
      c * (m : ℝ) ^ (n + 1) ≤ Module.finrank k ↥(L.V m))
    (hyperplane : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (Module.finrank k (L.W σ m) : ℝ) ≤ C * (m : ℝ) ^ n)
    (B : ∀ m, ↥(L.T m) → Finset (canonicalPlaces k).Place)
    (model : ∀ m t u, u ∉ B m t → SpreadData (fun p => point p ∈ U)
      ((canonicalPlaces k).abv u).toMonoidWithZeroHom
      (fun p a i => residueEval R φ (f a i) p)
      (fun p a j => residueEval R φ
        (L.scale m t * algebraMap affine F (generators j) / L.J a ^ m) p))
    (K : (canonicalPlaces k).Place → Type)
    [∀ u, NormedField (K u)] [∀ u, ProperSpace (K u)]
    (embed : ∀ u, k →+* K u)
    (hnorm : ∀ u z, ‖embed u z‖ = (canonicalPlaces k).abv u z)
    (charts : ∀ u, StandardOpenCharts L.chart R φ (embed u) x (fun p => point p ∈ U)) :
    ¬ DenseRange point := by
  classical
  let coords : D → ↥L.Hyper := fun j => ⟨_, hyper j⟩
  let localData (u : (canonicalPlaces k).Place) :=
    (charts u).toCompact ((canonicalPlaces k).abv u) (hnorm u) hx
  letI : Countable F := functionField_countable k affine F
  letI : Algebra.EssFiniteType ℚ F := functionField_essFiniteType k affine F
  obtain ⟨m, hm, t, ht⟩ := L.twisted_of_growth σ hσ n hc big hyperplane
  obtain ⟨bad, closed, proper, regular, forms⟩ := projective_presentations
    affine x R φ point hU hne i₀ (fun p hp => (normalized p hp).trans_ne one_ne_zero)
    generators generate spec heval chart_eval domain
  have northcott := projective_northcott (canonicalPlaces k).abv (canonicalPlaces k).weight
    x hx inj (canonicalPlaces k).weight_nonneg (canonicalPlaces_unit k)
    (canonicalPlaces_product_formula k)
    (scalar_northcott k (canonicalPlaces k) (canonicalPlaces_localSum k))
  have hf (a : A) (i : I) : f a i ≠ 0 := by
    intro h
    apply (frame a).ne_zero i
    rw [← differentials, h, map_zero]
  let funcs : Set F := insert (L.scale m t)
    (Set.range L.J ∪ Set.range (fun ai : A × I => f ai.1 ai.2))
  have hfin : funcs.Finite :=
    ((Set.finite_range L.J).union (Set.finite_range (fun ai : A × I => f ai.1 ai.2))).insert _
  obtain ⟨O, ho, hnonempty, hsub, havoid⟩ := exists_open_avoiding_finite
    hU hne bad closed proper (hfin.union (hfin.image (fun z => z⁻¹)))
  have hreg (p : P) (hp : point p ∈ O) (z : F) (hz : z ∈ funcs) :
      z ∈ R p ∧ z⁻¹ ∈ R p :=
    ⟨regular z p (havoid _ hp z (.inl hz)),
     regular _ p (havoid _ hp _ (.inr ⟨z, hz, rfl⟩))⟩
  refine not_dense_of_integral_atlas canonicalPlaces
    (relative_bound_of_generated canonicalPlaces generated canonicalPlaces_localSum external)
    x R φ (fun j => algebraMap affine F (generators j)) (L.scale m t) f L.J m
    basis determinant point closedPoint northcott ho hnonempty bad closed proper regular forms
    (canonicalPlaces k).weight_nonneg hm (canonicalPlaces_nonarchimedean k)
    (canonicalPlaces_unit k) (canonicalPlaces_product_formula k) hx L.J_ne hf ?_ ?_ ht ?_
    ?_ (B m t) ?_
    (fun u => D → K u.val) (fun u => (localData u.val).s) (fun u => (localData u.val).hs)
    (fun u => (localData u.val).lift) (fun u p _ => (localData u.val).hlift p)
    (fun u => (localData u.val).valid)
    (fun u z a j => (localData u.val).ext a (L.coeff coords m t a j) z) ?_ ?_
  · exact fun p hp a => hreg p hp (L.J a)
      (Set.mem_insert_of_mem _ (.inl ⟨a, rfl⟩))
  · exact fun p hp a i => hreg p hp (f a i)
      (Set.mem_insert_of_mem _ (.inr ⟨(a,i), rfl⟩))
  · exact fun p hp => hreg p hp _ (Set.mem_insert _ _)
  · intro p hp j
    obtain ⟨hmem, h⟩ := heval p (hsub hp) (generators j)
    refine ⟨hmem, ?_⟩
    rw [h, chart_eval, normalized p (hsub hp), div_one]
  · intro u h
    let M := (model m t u h).toIntegralChartModel
    exact ⟨M.special, M.reducePoint, M.chart, M.cover, M.integers, M.bounded,
      fun p hp => M.units p (hsub hp), fun p hp => M.ratios p (hsub hp)⟩
  · intro u z hz
    obtain ⟨a,ha,hc'⟩ := (localData u.val).hlocal z hz
    exact ⟨a,ha,fun j => hc' (L.coeff coords m t a j)⟩
  · intro u p hp a ha j
    exact (localData u.val).hagrees p (hsub hp) a ha (L.coeff coords m t a j)

end Q473.Height
