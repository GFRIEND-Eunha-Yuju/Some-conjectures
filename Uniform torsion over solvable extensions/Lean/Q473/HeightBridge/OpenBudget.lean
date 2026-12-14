import Q473.HeightBridge.CoordinateIdeal
import Q473.HeightBridge.CoverBudget
import Q473.HeightBridge.FractionBudget
import Q473.HeightBridge.IntegralCharts
import Q473.HeightBridge.Residue
import Q473.HeightBridge.Support
import Q473.HeightBridge.Projective
import Q473.HeightBridge.GeneratedHeight

/-! Uniform local bounds directly from a standard open covering of Proj. -/

open Filter

namespace Q473.Height

variable {P F k A D I V : Type} [Field k] [Field F] [Algebra k F]
    [Fintype A] [Nonempty A] [Fintype D] [Nonempty D] [Finite I]

theorem bounds_on_standard_opens
    (v : V → AbsoluteValue k ℝ)
    (hv : ∀ᶠ u in cofinite, ∀ y z : k, v u (y + z) ≤ max (v u y) (v u z))
    (hu : ∀ z : k, z ≠ 0 → ∀ᶠ u in cofinite, v u z = 1)
    (step : V → ℝ)
    (x : P → D → k) (hx : ∀ p, x p ≠ 0)
    (R : P → Subring F) (φ : ∀ p, R p →+* k)
    (L : A → Subalgebra k F)
    (equations : Ideal (MvPolynomial D k)) (Q : A → MvPolynomial D k)
    (d : A → ℕ) (hq : ∀ a, (Q a).IsHomogeneous (d a))
    (hvanish : ∀ p (c : k) g, g ∈ equations → MvPolynomial.eval (c • x p) g = 0)
    (hcover : ∀ i, MvPolynomial.X i ∈ (equations ⊔ Ideal.span (Set.range Q)).radical)
    (present : ∀ a (z : L a), ∃ (r : ℕ) (N : MvPolynomial D k),
      N.IsHomogeneous (d a * r) ∧ ∀ p, MvPolynomial.eval (x p) (Q a) ≠ 0 →
        z.val ∈ R p ∧ residueEval R φ z.val p =
          MvPolynomial.eval (x p) N / MvPolynomial.eval (x p) (Q a) ^ r)
    (f : A → I → F) (hf : ∀ a i, f a i ≠ 0)
    (units : ∀ a i, f a i ∈ L a ∧ (f a i)⁻¹ ∈ L a)
    (ratios : ∀ a, D → L a) :
    ∃ (bad : Finset V) (C b : V → ℝ),
      (∀ u, 1 ≤ C u) ∧ (∀ u, 0 ≤ b u) ∧
      (∀ u, u ∉ bad → C u = 1 ∧ b u = 0) ∧
      ∀ p u, ∃ a, unitPenalty (v u) (step u) (fun i => residueEval R φ (f a i) p) ≤ b u ∧
        ∀ j, v u (residueEval R φ (ratios a j).val p) ≤ C u := by
  classical
  obtain ⟨N, G, hG⟩ := coordinate_powers_of_radical x equations Q hvanish hcover
  obtain ⟨B, hB, hB', pick⟩ := cover_budget v hv hu x Q N G hG
  let family (a : A) : D ⊕ (I ⊕ I) → L a :=
    Sum.elim (ratios a) (Sum.elim (fun i => ⟨f a i, (units a i).1⟩)
      (fun i => ⟨(f a i)⁻¹, (units a i).2⟩))
  choose power num hnum hspec using fun a j => present a (family a j)
  obtain ⟨C, hC, hC', compare⟩ := fraction_budget v hv hu Q d hq B hB hB'
    num power hnum
  let b (u : V) := if C u = 1 then (0 : ℝ) else max 0 (step u)
  have hfinite := eventually_cofinite.mp hC'
  refine ⟨hfinite.toFinset, C, b, hC, ?_, ?_, ?_⟩
  · intro u
    unfold b
    split
    · exact le_rfl
    · exact le_max_left _ _
  · intro u hu'
    have h : C u = 1 := by
      by_contra hne
      exact hu' (hfinite.mem_toFinset.mpr hne)
    exact ⟨h, by simp [b, h]⟩
  · intro p u
    obtain ⟨c, hc, hnorm, hi⟩ := normalize_at_place (v u) (x p) (hx p)
    obtain ⟨a, ha⟩ := pick u p c hnorm hi
    obtain ⟨hne, hbound⟩ := compare u (x p) c hc hnorm a ha
    have estimate (j : D ⊕ (I ⊕ I)) :
        v u (residueEval R φ (family a j).val p) ≤ C u := by
      rw [(hspec a j p hne).2]
      exact hbound j
    refine ⟨a, ?_, fun j => estimate (.inl j)⟩
    by_cases h : C u = 1
    · have hu' (i : I) : v u (residueEval R φ (f a i) p) = 1 := by
        have heq := residueEval_mul_inv R φ (hf a i)
          (hspec a (.inr (.inl i)) p hne).1 (hspec a (.inr (.inr i)) p hne).1
        exact abv_eq_one_of_integral_pair (v u).toMonoidWithZeroHom
          ⟨(v u).nonneg _, (estimate (.inr (.inl i))).trans h.le⟩
          ((estimate (.inr (.inr i))).trans h.le) heq
      rw [unitPenalty_of_units _ _ _ hu']
      simp [b, h]
    · unfold unitPenalty b
      rw [if_neg h]
      split
      · exact le_max_left _ _
      · exact le_max_right _ _

end Q473.Height

open Filter Module
open scoped Topology

namespace Q473.Height

variable {P F k A I D : Type} [Field F] [CharZero F] [Field k] [NumberField k]
    [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
    [Fintype D] [Nonempty D]

set_option maxHeartbeats 400000 in
/-- The affine chart is normalized at the zeroth coordinate. The local
places and their normalization are the canonical ones over a number field. -/
theorem not_dense_standard_opens
    (affine : Type) [CommRing affine] [Algebra k affine] [Algebra.FiniteType k affine]
    [Algebra affine F] [IsFractionRing affine F] [Algebra k F] [IsScalarTower k affine F]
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
    (equations : Ideal (MvPolynomial D k)) (Q : A → MvPolynomial D k)
    (d : A → ℕ) (hq : ∀ a, (Q a).IsHomogeneous (d a))
    (hvanish : ∀ p (c : k) g, g ∈ equations → MvPolynomial.eval (c • x p) g = 0)
    (hcover : ∀ i, MvPolynomial.X i ∈ (equations ⊔ Ideal.span (Set.range Q)).radical)
    (present : ∀ a (z : L.chart a), ∃ (r : ℕ) (N : MvPolynomial D k),
      N.IsHomogeneous (d a * r) ∧ ∀ p, MvPolynomial.eval (x p) (Q a) ≠ 0 →
        z.val ∈ R p ∧ residueEval R φ z.val p =
          MvPolynomial.eval (x p) N / MvPolynomial.eval (x p) (Q a) ^ r)
    (units : ∀ a i, f a i ∈ L.chart a ∧ (f a i)⁻¹ ∈ L.chart a) :
    ¬ DenseRange point := by
  classical
  let coords : D → ↥L.Hyper := fun j => ⟨_, hyper j⟩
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
  obtain ⟨S, bound, penalty, hb, hp, hgood, hbounds⟩ := bounds_on_standard_opens
    (canonicalPlaces k).abv (canonicalPlaces_nonarchimedean k) (canonicalPlaces_unit k)
    (canonicalPlaces k).step x hx R φ L.chart equations Q d hq hvanish hcover present
    f hf units (L.coeff coords m t)
  refine not_dense_of_coordinates (canonicalPlaces k).abv (canonicalPlaces k).weight
    (canonicalPlaces k).step (canonicalPlaces k).cost x (residueEval R φ)
    (fun j => L.scale m t * algebraMap affine F (generators j)) (residueEval R φ (L.scale m t))
    f L.J m S bound penalty basis determinant ?_ point closedPoint northcott ho hnonempty
    bad closed proper (residueEval_regular R φ point bad regular) forms
    (canonicalPlaces k).weight_nonneg hm (canonicalPlaces_nonarchimedean k)
    (canonicalPlaces_unit k) (canonicalPlaces_product_formula k) hx L.J_ne hf ?_ ?_ ?_ ?_
    hb hp hgood (fun p _ u => hbounds p u)
  · intro s
    exact Atlas.relativeInput_of_varying (fun K _ _ => (canonicalPlaces K).jacobianData)
      (coordinateAtlas (canonicalPlaces k).abv (canonicalPlaces k).weight
        (canonicalPlaces k).step (canonicalPlaces k).cost x (residueEval R φ)
        (fun j => L.scale m t * algebraMap affine F (generators j)) (residueEval R φ (L.scale m t))
        f L.J m s S bound penalty)
      rfl rfl rfl rfl rfl
      (relative_bound_of_generated canonicalPlaces generated canonicalPlaces_localSum external)
  · intro p h a
    obtain ⟨h₁,h₂⟩ := hreg p h (L.J a) (Set.mem_insert_of_mem _ (.inl ⟨a, rfl⟩))
    exact residueEval_ne_zero R φ (L.J_ne a) h₁ h₂
  · intro p h a i
    obtain ⟨h₁,h₂⟩ := hreg p h (f a i) (Set.mem_insert_of_mem _ (.inr ⟨(a,i), rfl⟩))
    exact residueEval_ne_zero R φ (hf a i) h₁ h₂
  · intro p h
    obtain ⟨h₁,h₂⟩ := hreg p h (L.scale m t) (Set.mem_insert _ _)
    exact residueEval_ne_zero R φ ht h₁ h₂
  · intro p h j
    obtain ⟨hmem, hv⟩ := heval p (hsub h) (generators j)
    rw [residueEval_mul R φ (hreg p h (L.scale m t) (Set.mem_insert _ _)).1 hmem,
      hv, chart_eval, normalized p (hsub h), div_one]

end Q473.Height
