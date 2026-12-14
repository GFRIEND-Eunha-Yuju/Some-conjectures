import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
At the generic point of a divisor, take the local ring inside the function
field. Inverting the logarithmic Jacobian over that ring keeps all the
coefficients of the new derivations in the ring. The argument works for
any invariant ideal and does not require characteristic zero.
-/

namespace Q474.Geometry

variable {K F κ : Type*} [Field K] [Field F] [Algebra K F]

/-- View an ideal of the local ring as a vector subspace of the field. -/
def idealInField (R : Subalgebra K F) (I : Ideal R) : Submodule K F where
  carrier := {v | ∃ a : R, a ∈ I ∧ (a : F) = v}
  zero_mem' := ⟨0, I.zero_mem, rfl⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, I.add_mem ha hb, rfl⟩
  smul_mem' := by
    rintro k _ ⟨a, ha, rfl⟩
    exact ⟨algebraMap K R k * a, I.mul_mem_left _ ha, (Algebra.smul_def k (a : F)).symm⟩

theorem mem_idealInField (R : Subalgebra K F) (I : Ideal R) (a : R) :
    (a : F) ∈ idealInField R I ↔ a ∈ I := by
  constructor
  · rintro ⟨b, hb, heq⟩
    exact (Subtype.ext heq : b = a) ▸ hb
  · exact fun ha => ⟨a, ha, rfl⟩

theorem idealInField_mul_mem (R : Subalgebra K F) (I : Ideal R)
    (r : R) (v : F) (hv : v ∈ idealInField R I) :
    (r : F) * v ∈ idealInField R I := by
  obtain ⟨a, ha, rfl⟩ := hv
  exact ⟨r * a, I.mul_mem_left r ha, rfl⟩

/-- On a graph chart, the equation is a unit precisely when its image
in the function field is outside the image of the maximal ideal. -/
theorem notMem_maximalIdealInField (R : Subalgebra K F) [IsLocalRing R] (a : R) :
    (a : F) ∉ idealInField R (IsLocalRing.maximalIdeal R) ↔ IsUnit a := by
  rw [mem_idealInField, IsLocalRing.notMem_maximalIdeal]

variable [Fintype κ]

/-- A linear combination with coefficients in the local ring. -/
noncomputable def logRow (R : Subalgebra K F)
    (T : κ → F →ₗ[K] F) (row : κ → R) : F →ₗ[K] F where
  toFun v := ∑ i, (row i : F) * T i v
  map_add' v w := by simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' k v := by
    change (∑ i, (row i : F) * T i (k • v)) = k • ∑ i, (row i : F) * T i v
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    exact Algebra.mul_smul_comm k (row i : F) (T i v)

theorem logRow_leibniz (R : Subalgebra K F)
    (T : κ → F →ₗ[K] F) (row : κ → R)
    (leibniz : ∀ i y z, T i (y * z) = T i y * z + y * T i z) (y z : F) :
    logRow R T row (y * z) = logRow R T row y * z + y * logRow R T row z := by
  change (∑ i, (row i : F) * T i (y * z)) =
    (∑ i, (row i : F) * T i y) * z + y * ∑ i, (row i : F) * T i z
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [leibniz, mul_add, mul_assoc (row i : F) (T i y) z, mul_left_comm (row i : F) y]

theorem logRow_mem (R : Subalgebra K F) (W : Submodule K F)
    (T : κ → F →ₗ[K] F) (row : κ → R)
    (closed : ∀ r : R, ∀ v ∈ W, (r : F) * v ∈ W)
    (stable : ∀ i v, v ∈ W → T i v ∈ W) (v : F) (hv : v ∈ W) :
    logRow R T row v ∈ W := by
  change (∑ i, (row i : F) * T i v) ∈ W
  exact W.sum_mem fun i _ => closed (row i) (T i v) (stable i v hv)

variable [DecidableEq κ]

/-- The rows are indexed by the old derivations and the columns by the
coordinates. The identity used here is the left inverse identity. -/
theorem logRow_inverse_coord (R : Subalgebra K F) (x : κ → F)
    (T : κ → F →ₗ[K] F) (J : Matrix κ κ R)
    (entries : ∀ i j, T i (x j) = (J i j : F) * x j) (det : IsUnit J.det)
    (i j : κ) :
    logRow R T (J⁻¹ i) (x j) = if i = j then x j else 0 := by
  change (∑ k, (J⁻¹ i k : F) * T k (x j)) = _
  calc
    _ = R.val ((J⁻¹ * J) i j) * x j := by
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [entries, map_mul]
      exact (mul_assoc (J⁻¹ i k : F) (J k j : F) (x j)).symm
    _ = _ := by
      rw [Matrix.nonsing_inv_mul J det, Matrix.one_apply]
      split <;> simp

/-- In a local logarithmic frame, a unit determinant gives Euler operators
preserving the given subspace. For an ideal use `idealInField_mul_mem`. -/
theorem exists_euler_of_logJacobian (R : Subalgebra K F) (W : Submodule K F)
    (x : κ → F) (T : κ → F →ₗ[K] F) (J : Matrix κ κ R)
    (closed : ∀ r : R, ∀ v ∈ W, (r : F) * v ∈ W)
    (leibniz : ∀ i y z, T i (y * z) = T i y * z + y * T i z)
    (stable : ∀ i v, v ∈ W → T i v ∈ W)
    (entries : ∀ i j, T i (x j) = (J i j : F) * x j) (det : IsUnit J.det) :
    ∃ D : κ → F →ₗ[K] F,
      (∀ i y z, D i (y * z) = D i y * z + y * D i z) ∧
      (∀ i j, D i (x j) = if i = j then x j else 0) ∧
      ∀ i v, v ∈ W → D i v ∈ W :=
  ⟨fun i => logRow R T (J⁻¹ i),
    fun i => logRow_leibniz R T (J⁻¹ i) leibniz,
    logRow_inverse_coord R x T J entries det,
    fun i => logRow_mem R W T (J⁻¹ i) closed stable⟩

end Q474.Geometry
