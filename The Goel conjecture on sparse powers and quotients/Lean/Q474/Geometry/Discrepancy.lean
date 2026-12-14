import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
Local calculation for the discrepancy in §4.  The distinguished row is the
derivative transverse to the exceptional divisor. Multiplying just that row
by the uniformizer makes all the column powers simultaneously divisible.
-/

namespace Q474.Geometry

variable {R ι : Type*} [CommRing R]

/-- A derivation scaled to preserve the uniformizer ideal preserves every power. -/
theorem pow_dvd_scaled_derivative (u s : R) (D : R → R)
    (leibniz : ∀ x y, D (x * y) = D x * y + x * D y)
    (stable : u ∣ s * D u) (a : ℕ) (x : R) (hx : u ^ a ∣ x) :
    u ^ a ∣ s * D x := by
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨z, hz⟩ := stable
  induction a with
  | zero => simp
  | succ a ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨z * y + w, ?_⟩
    calc
      _ = (s * D u) * (u ^ a * y) + u * (s * D (u ^ a * y)) := by
        rw [pow_succ', mul_assoc u, leibniz]
        ring
      _ = _ := by rw [hz, hw, pow_succ]; ring

variable [Fintype ι] [DecidableEq ι]

/-- One transverse row suffices, irrespective of the number of parameters. -/
theorem pow_sum_dvd_scaled_det (u : R) (row : ι) (a : ι → ℕ)
    (J : Matrix ι ι R)
    (columns : ∀ i j, u ^ a j ∣ (if i = row then u else 1) * J i j) :
    u ^ (∑ j, a j) ∣ u * J.det := by
  let quotients : Matrix ι ι R := Matrix.of fun i j => Classical.choose (columns i j)
  have factor :
      Matrix.diagonal (fun i => if i = row then u else 1) * J =
        quotients * Matrix.diagonal (fun j => u ^ a j) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (quotients i j)]
    exact Classical.choose_spec (columns i j)
  have h := congrArg Matrix.det factor
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Finset.prod_pow_eq_pow_sum, mul_comm quotients.det] at h
  exact ⟨quotients.det, by simpa using h⟩

/-- Parameters not cutting out the center can be given exponent zero. -/
theorem jacobian_pow_dvd (u : R) (row : ι) (a : ι → ℕ)
    (x : ι → R) (D : ι → R → R) (J : Matrix ι ι R)
    (leibniz : ∀ i y z, D i (y * z) = D i y * z + y * D i z)
    (tangent : ∀ i, i ≠ row → u ∣ D i u)
    (parameters : ∀ j, u ^ a j ∣ x j)
    (entries : ∀ i j, J i j = D i (x j)) :
    u ^ (∑ j, a j) ∣ u * J.det := by
  apply pow_sum_dvd_scaled_det u row a J
  intro i j
  rw [entries]
  apply pow_dvd_scaled_derivative u _ (D i) (leibniz i) _ (a j) (x j) (parameters j)
  by_cases h : i = row
  · rw [ite_eq_left h]
    exact dvd_mul_right _ _
  · rw [ite_eq_right h, one_mul]
    exact tangent i h

/-- The hypothesis on the next power is the upper half of exact order
at a nonzero determinant. The argument works in any domain. -/
theorem jacobian_order_lower_bound [IsDomain R] (u : R) (hu : u ≠ 0)
    (J : Matrix ι ι R) (a : ι → ℕ) (order : ℕ)
    (divides : u ^ (∑ j, a j) ∣ u * J.det)
    (nextPower : ¬ u ^ (order + 1) ∣ J.det) :
    (∑ j, a j) ≤ order + 1 := by
  by_contra h
  have hle : order + 1 + 1 ≤ ∑ j, a j := by omega
  obtain ⟨w, hw⟩ := (pow_dvd_pow u hle).trans divides
  rw [pow_succ' u (order + 1), mul_assoc] at hw
  exact nextPower ⟨w, mul_left_cancel₀ hu hw⟩

/-- For an interior center the lower bound is codimension minus one.
On the boundary it is codimension minus the number of boundary branches. -/
theorem discrepancy_lower_bound (center boundary : Finset ι) (a : ι → ℕ)
    (order : ℕ) (sub : boundary ⊆ center)
    (positive : ∀ i ∈ center, 1 ≤ a i)
    (jacobian : (∑ j, a j) ≤ order + 1) :
    (if boundary = ∅ then center.card - 1 else center.card - boundary.card) ≤
      order + (if boundary = ∅ then 0 else 1) - ∑ j ∈ boundary, a j := by
  have within : (∑ j ∈ center, a j) ≤ order + 1 :=
    le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ center)) jacobian
  have count : (center \ boundary).card ≤ ∑ j ∈ center \ boundary, a j := by
    simpa using (Finset.sum_le_sum (s := center \ boundary)
      (f := fun _ => (1 : ℕ)) (g := a)
      (fun i hi => positive i (Finset.mem_sdiff.mp hi).1))
  rw [Finset.card_sdiff_of_subset sub] at count
  rw [← Finset.sum_sdiff sub] at within
  by_cases h : boundary = ∅
  · subst boundary
    simp only [Finset.card_empty, Nat.sub_zero, Finset.sum_empty, ite_true] at count within ⊢
    omega
  · rw [ite_eq_right h, ite_eq_right h]
    omega

/-- An exceptional center has codimension at least two and is not a
whole stratum of the boundary. -/
theorem discrepancy_pos (center boundary : Finset ι) (a : ι → ℕ)
    (order : ℕ) (sub : boundary ⊆ center)
    (codim : 2 ≤ center.card) (proper : boundary.card < center.card)
    (positive : ∀ i ∈ center, 1 ≤ a i)
    (jacobian : (∑ j, a j) ≤ order + 1) :
    1 ≤ order + (if boundary = ∅ then 0 else 1) - ∑ j ∈ boundary, a j := by
  refine le_trans ?_ (discrepancy_lower_bound center boundary a order sub positive jacobian)
  split <;> omega

/-- The signed coefficient of the reduced inverse image of the boundary
plus the relative canonical divisor, evaluated from the local derivatives. -/
theorem jacobian_discrepancy_pos [IsDomain R] (u : R) (hu : u ≠ 0)
    (row : ι) (a : ι → ℕ) (x : ι → R) (D : ι → R → R) (J : Matrix ι ι R)
    (leibniz : ∀ i y z, D i (y * z) = D i y * z + y * D i z)
    (tangent : ∀ i, i ≠ row → u ∣ D i u)
    (parameters : ∀ j, u ^ a j ∣ x j)
    (entries : ∀ i j, J i j = D i (x j))
    (order : ℕ) (nextPower : ¬ u ^ (order + 1) ∣ J.det)
    (center boundary : Finset ι) (sub : boundary ⊆ center)
    (codim : 2 ≤ center.card) (proper : boundary.card < center.card)
    (positive : ∀ i ∈ center, 1 ≤ a i) :
    (1 : ℤ) ≤ (order : ℤ) + (if boundary = ∅ then 0 else 1) -
      ((∑ j ∈ boundary, a j : ℕ) : ℤ) := by
  have h := discrepancy_pos center boundary a order sub codim proper positive
    (jacobian_order_lower_bound u hu J a order
      (jacobian_pow_dvd u row a x D J leibniz tangent parameters entries) nextPower)
  by_cases hzero : boundary = ∅
  · rw [ite_eq_left hzero] at h ⊢
    omega
  · rw [ite_eq_right hzero] at h ⊢
    omega

/-- A computable multiplier, including when there are no exceptional divisors. -/
theorem discrepancy_multiplier {E : Type*} (s : Finset E) (c m : E → ℕ)
    (positive : ∀ e ∈ s, 1 ≤ c e) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ e ∈ s, m e ≤ L * c e := by
  refine ⟨1 + ∑ e ∈ s, m e, Nat.le_add_right _ _, ?_⟩
  intro e he
  have bound := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) he
  calc
    m e ≤ 1 + ∑ j ∈ s, m j := bound.trans (Nat.le_add_left _ _)
    _ ≤ (1 + ∑ j ∈ s, m j) * c e := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (1 + ∑ j ∈ s, m j) (positive e he)

end Q474.Geometry
