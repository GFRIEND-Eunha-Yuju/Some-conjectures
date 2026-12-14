import Mathlib
import Q476.GrowthAbsolute
import Q476.GrowthPolynomial
import Q476.GrowthOpenCover

/-! A uniform upper bound on a regular domain from local homogeneous
    presentations. The topology on X is the one on the source points. -/

namespace Q476.Growth

structure PolynomialChart (K ι : Type*) [Field K] where
  degree : ℕ
  poly : ι → MvPolynomial ι K
  homogeneous : ∀ i, (poly i).IsHomogeneous degree

variable {K ι X : Type*} [Field K] [NumberField K] [Finite ι]

def PolynomialChart.represents (chart : PolynomialChart K ι)
    (P Q : Projectivization K (ι → K)) : Prop :=
  ∃ (x : ι → K) (hx : x ≠ 0) (hy : (fun i => MvPolynomial.eval x (chart.poly i)) ≠ 0),
    P = Projectivization.mk K x hx ∧
    Q = Projectivization.mk K (fun i => MvPolynomial.eval x (chart.poly i)) hy

theorem PolynomialChart.bound (chart : PolynomialChart K ι) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ P Q, chart.represents P Q →
      absoluteHeight Q ≤ A * (absoluteHeight P + 1) := by
  obtain ⟨A, hA, bound⟩ := polynomial_chart_bound chart.homogeneous
  refine ⟨A, hA, ?_⟩
  rintro P Q ⟨x, hx, hy, hP, hQ⟩
  exact absoluteHeight_affine hA (bound P Q x hx hy hP hQ)

theorem finite_chart_bound (charts : Finset (PolynomialChart K ι)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ P Q, (∃ chart ∈ charts, chart.represents P Q) →
      absoluteHeight Q ≤ A * (absoluteHeight P + 1) := by
  choose coeff valid using (fun chart : PolynomialChart K ι => chart.bound)
  obtain ⟨B, upper⟩ := (charts.finite_toSet.image coeff).bddAbove
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  rintro P Q ⟨chart, member, represents⟩
  have hcoeff : coeff chart ≤ B := upper ⟨chart, member, rfl⟩
  exact ((valid chart).2 P Q represents).trans
    (mul_le_mul_of_nonneg_right (hcoeff.trans (le_max_right 1 B))
      (add_nonneg (absoluteHeight_nonneg P) zero_le_one))

open TopologicalSpace

/-- The map need only be represented on U. The cover can have many
    different homogeneous degrees, with no global presentation required. -/
theorem regular_domain_bound [TopologicalSpace X] [NoetherianSpace X]
    {embed : X → Projectivization K (ι → K)} {g : X → X} {U : Set X}
    (localModel : ∀ x ∈ U, ∃ chart : PolynomialChart K ι, ∃ W : Set X,
      IsOpen W ∧ x ∈ W ∧ ∀ y ∈ U, y ∈ W → chart.represents (embed y) (embed (g y))) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x ∈ U,
      absoluteHeight (embed (g x)) ≤ A * (absoluteHeight (embed x) + 1) := by
  obtain ⟨charts, cover⟩ := finite_local_models (U := U)
    (works := fun (chart : PolynomialChart K ι) y =>
      chart.represents (embed y) (embed (g y))) localModel
  obtain ⟨A, hA, bound⟩ := finite_chart_bound charts
  exact ⟨A, hA, fun x hx => bound _ _ (cover x hx)⟩

/-- Both height inputs to the search, on an arbitrary legal orbit. -/
theorem projective_orbit_control [TopologicalSpace X] [NoetherianSpace X]
    {embed : X → Projectivization K (ι → K)} {g : X → X} {U : Set X}
    (hinj : Function.Injective embed)
    (localModel : ∀ x ∈ U, ∃ chart : PolynomialChart K ι, ∃ W : Set X,
      IsOpen W ∧ x ∈ W ∧ ∀ y ∈ U, y ∈ W → chart.represents (embed y) (embed (g y)))
    {x : ℕ → X} (legal : ∀ i, x i ∈ U) (orbit : ∀ i, x (i+1) = g (x i)) :
    (∀ t : ℝ, {p : X | absoluteHeight (embed p) ≤ t}.Finite) ∧
    ∃ A : ℝ, 1 ≤ A ∧ ∀ i,
      absoluteHeight (embed (x (i+1))) ≤ A * (absoluteHeight (embed (x i)) + 1) := by
  obtain ⟨A, hA, bound⟩ := regular_domain_bound (embed := embed) (g := g) localModel
  refine ⟨embedded_northcott hinj, A, hA, ?_⟩
  intro i
  rw [orbit i]
  exact bound (x i) (legal i)

end Q476.Growth
