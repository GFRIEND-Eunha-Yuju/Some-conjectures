import Q473.Height.CompactAtlas

/-!
# Integral charts and local Jacobian charges

At a good place the special-fibre chart containing the reduction of the
point supplies integral values of the ratios and of both members of each
inverse pair. At an exceptional place we use the compact set of local
points and continuous extensions of the ratios. The charge takes two
possible values, with step zero at the infinite places.
-/

open Filter
open scoped Topology

namespace Q473.Height

variable {P V A I D k : Type*} [Field k]

/-- The local data supplied by an integral model at one good place.
The inverse of a unit is recorded as an integral witness, so nonvanishing
of the value does not have to be assumed separately. -/
structure IntegralChartModel (admissible : P → Prop) (abv : k →*₀ ℝ)
    (unitValue : P → A → I → k) (ratio : P → A → D → k) where
  special : Type*
  reducePoint : P → special
  chart : A → Set special
  cover : ∀ z, ∃ a, z ∈ chart a
  integers : Subring k
  bounded : ∀ x ∈ integers, 0 ≤ abv x ∧ abv x ≤ 1
  units : ∀ p, admissible p → ∀ a, reducePoint p ∈ chart a →
    ∀ i, unitValue p a i ∈ integers ∧
      ∃ y ∈ integers, unitValue p a i * y = 1
  ratios : ∀ p, admissible p → ∀ a, reducePoint p ∈ chart a →
    ∀ j, ratio p a j ∈ integers

/-- If both members of an inverse pair have absolute value at most one,
the first has absolute value one. -/
theorem abv_eq_one_of_integral_pair (abv : k →*₀ ℝ) {x y : k}
    (hx : 0 ≤ abv x ∧ abv x ≤ 1) (hy : abv y ≤ 1) (hxy : x * y = 1) :
    abv x = 1 := by
  apply le_antisymm hx.2
  calc
    (1 : ℝ) = abv x * abv y := by rw [← map_mul, hxy, map_one]
    _ ≤ abv x * 1 := mul_le_mul_of_nonneg_left hy hx.1
    _ = abv x := mul_one _

/-- The same chart controls every ratio and every unit at the chosen point. -/
theorem IntegralChartModel.choose {admissible : P → Prop} {abv : k →*₀ ℝ}
    {unitValue : P → A → I → k} {ratio : P → A → D → k}
    (model : IntegralChartModel admissible abv unitValue ratio)
    {p : P} (hp : admissible p) :
    ∃ a, (∀ i, abv (unitValue p a i) = 1) ∧ ∀ j, abv (ratio p a j) ≤ 1 := by
  obtain ⟨a, ha⟩ := model.cover (model.reducePoint p)
  refine ⟨a, ?_, fun j => (model.bounded _ (model.ratios p hp a ha j)).2⟩
  intro i
  obtain ⟨hx, y, hy, hxy⟩ := model.units p hp a ha i
  exact abv_eq_one_of_integral_pair abv (model.bounded _ hx) (model.bounded y hy).2 hxy

/-- A place-dependent step bounds the charge independently of the point,
including when a tuple is empty or the step vanishes. -/
theorem charge_le_max_step (abv : k →*₀ ℝ) (penalty : (I → k) → ℝ) (step : ℝ)
    (hzero : ∀ f : I → k, (∀ i, abv (f i) = 1) → penalty f = 0)
    (hstep : ∀ f : I → k, (∃ i, abv (f i) ≠ 1) → penalty f = step) (f : I → k) :
    penalty f ≤ max 0 step := by
  classical
  by_cases h : ∀ i, abv (f i) = 1
  · rw [hzero f h]
    exact le_max_left _ _
  · rw [hstep f (not_forall.mp h)]
    exact le_max_right _ _

/-- Construct the four bound fields of `Atlas.LocalFacts`. Here `ratio`
is the value of the regular quotient at an admissible point. No assumption
about a uniform bound for those values or charges appears in the inputs. -/
theorem exists_integral_regular_bounds [Finite D]
    (bad : Finset V) (admissible : P → Prop) (abv : V → k →*₀ ℝ)
    (unitValue : P → A → I → k) (ratio : P → A → D → k)
    (penalty : V → (I → k) → ℝ) (step : V → ℝ)
    (hzero : ∀ v (f : I → k), (∀ i, abv v (f i) = 1) → penalty v f = 0)
    (hstep : ∀ v (f : I → k), (∃ i, abv v (f i) ≠ 1) → penalty v f = step v)
    (model : ∀ v, v ∉ bad → IntegralChartModel admissible (abv v) unitValue ratio)
    (X : ↥bad → Type*) [∀ v, TopologicalSpace (X v)]
    (s : ∀ v, Set (X v)) (hs : ∀ v, IsCompact (s v))
    (point : ∀ v, P → X v) (hpoint : ∀ v p, admissible p → point v p ∈ s v)
    (valid : ∀ v, X v → A → Prop) (extension : ∀ v, X v → A → D → ℝ)
    (hlocal : ∀ v, ∀ x ∈ s v, ∃ a, (∀ᶠ y in 𝓝 x, valid v y a) ∧
      ∀ j, ContinuousAt (fun y => extension v y a j) x)
    (hagrees : ∀ v p, admissible p → ∀ a, valid v (point v p) a →
      ∀ j, abv v.val (ratio p a j) = extension v (point v p) a j) :
    ∃ ratioBound penaltyBound : V → ℝ,
      (∀ v, 1 ≤ ratioBound v) ∧
      (∀ v, 0 ≤ penaltyBound v) ∧
      (∀ v, v ∉ bad → ratioBound v = 1 ∧ penaltyBound v = 0) ∧
      (∀ p, admissible p → ∀ v, ∃ a, penalty v (unitValue p a) ≤ penaltyBound v ∧
        ∀ j, abv v (ratio p a j) ≤ ratioBound v) := by
  refine exists_regular_bounds bad admissible (fun p v a => penalty v (unitValue p a))
    (fun p v a j => abv v (ratio p a j)) ?_ X s hs point hpoint valid extension
    hlocal hagrees ?_
  · intro v hv p hp
    obtain ⟨a, hu, hr⟩ := (model v hv).choose hp
    exact ⟨a, hzero v (unitValue p a) hu, hr⟩
  · intro v
    refine ⟨max 0 (step v.val), ?_⟩
    intro p _ a _
    exact charge_le_max_step (abv v.val) (penalty v.val) (step v.val)
      (hzero v.val) (hstep v.val) (unitValue p a)

end Q473.Height
