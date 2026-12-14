import Q473.HeightBridge.StandardScheme
import Q473.HeightBridge.FixedJacobian

/-! Height comparison from a single twisted pluricanonical section. -/

open Filter Module
open scoped Topology

namespace Q473.Height

variable {P F k A I D : Type} [Field F] [CharZero F] [Field k] [NumberField k]
    [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
    [Fintype D] [Nonempty D]

set_option maxHeartbeats 400000 in
/-- The affine chart is normalized at the zeroth coordinate. The local
places and their normalization are the canonical ones over a number field. -/
theorem not_dense_standard_opens_of_twist
    (affine : Type) [CommRing affine] [Algebra k affine] [Algebra.FiniteType k affine]
    [Algebra affine F] [IsFractionRing affine F] [Algebra k F] [IsScalarTower k affine F]
    (external : FixedRelativeJacobianAt k)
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
    (m : ℕ) (hm : 0 < m) (t : ↥(L.T m)) (ht : L.scale m t ≠ 0)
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
    exact Atlas.relativeInput_of_fixed
      (coordinateAtlas (canonicalPlaces k).abv (canonicalPlaces k).weight
        (canonicalPlaces k).step (canonicalPlaces k).cost x (residueEval R φ)
        (fun j => L.scale m t * algebraMap affine F (generators j)) (residueEval R φ (L.scale m t))
        f L.J m s S bound penalty)
      rfl rfl rfl rfl external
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
theorem not_dense_of_standard_projective_twist
    {X : Scheme.{0}} [IsIntegral X] [Nontrivial X]
    (base : X ⟶ Spec (CommRingCat.of k)) [IsSeparated base]
    (rational : P → (Spec (CommRingCat.of k) ⟶ X))
    (hbase : ∀ p, rational p ≫ base = 𝟙 _)
    (U : X.Opens) [Nonempty U]
    [Algebra k Γ(X, U)] [Algebra k X.functionField] [CharZero X.functionField]
    [IsFractionRing Γ(X, U) X.functionField] [IsScalarTower k Γ(X, U) X.functionField]
    (hscalar : algebraMap k Γ(X, U) = (SchemePoints.sectionScalar base U).hom)
    (q : MvPolynomial D k →ₐ[k] Γ(X, U)) (hq : Function.Surjective q)
    (external : FixedRelativeJacobianAt k)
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
    (m : ℕ) (hm : 0 < m) (t : ↥(L.T m)) (ht : L.scale m t ≠ 0)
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
  exact not_dense_standard_opens_of_twist Γ(X, U) external x
    (SchemePoints.R rational) (SchemePoints.φ rational) f L basis determinant
    (SchemePoints.point rational) (SchemePoints.closedPoint_of_section rational base hbase)
    U.isOpen hn hx inj i₀ normalized
    (fun j => q (MvPolynomial.X j)) (affine_chart_generators q hq)
    (SchemePoints.specAlg rational base hbase U hscalar)
    (SchemePoints.eval_section rational U) chart_eval (SchemePoints.domain rational)
    frame differentials hyper m hm t ht equations Q d hQ hvanish hcover present units

end Q473.Height
