import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Algebra on the chosen affine chart. The rows of [J, -B] present the
relations among the differentials. Finding the chart and identifying this
presentation with the geometric cotangent module are separate steps. -/

namespace Q478.Arith

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Over a polynomial ring the inverse coordinate t is a formal variable. -/
noncomputable def patchCramer (J : Matrix ι ι R) (B : Matrix ι κ R) (t : R) :
    Matrix ι κ R := t • (J.adjugate * B)

theorem patchCramer_identity (J : Matrix ι ι R) (B : Matrix ι κ R) (t : R) :
    J * patchCramer J B t = (t * J.det) • B := by
  rw [patchCramer, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_adjugate,
    Matrix.smul_mul, Matrix.one_mul, smul_smul]

theorem patchCramer_left (J : Matrix ι ι R) (t : R) (h : t * J.det = 1) :
    (t • J.adjugate) * J = 1 := by
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, h, one_smul]

theorem patchCramer_spec (J : Matrix ι ι R) (B : Matrix ι κ R) (t : R)
    (h : t * J.det = 1) :
    ∀ X : Matrix ι κ R, J * X = B ↔ X = patchCramer J B t := by
  intro X
  constructor
  · intro hx
    rw [← hx, patchCramer, ← Matrix.smul_mul, ← Matrix.mul_assoc,
      patchCramer_left J t h, Matrix.one_mul]
  · intro hx
    rw [hx, patchCramer_identity, h, one_smul]

/-- Evaluate the polynomial answer at any point of the inverse chart.
The inverse relation is imposed only after evaluation. -/
theorem patchCramer_specialize (f : R →+* S) (J : Matrix ι ι R)
    (B : Matrix ι κ R) (t : R) (h : f (t * J.det) = 1) :
    J.map f * (patchCramer J B t).map f = B.map f := by
  have hm : J.map f * (patchCramer J B t).map f =
      (J * patchCramer J B t).map f := by
    ext i j
    simp [Matrix.mul_apply, map_sum]
  rw [hm, patchCramer_identity]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [map_mul] at h
  rw [h, one_mul]

/-- For a row (or a list of rows), zero free coordinates are equivalent
to membership in the span of the given Jacobian relations. -/
theorem patchCramer_relations (J : Matrix ι ι R) (B : Matrix ι κ R) (t : R)
    (h : t * J.det = 1) (P : Matrix μ ι R) (Q : Matrix μ κ R) :
    P * patchCramer J B t + Q = 0 ↔
      ∃ U : Matrix μ ι R, P = U * J ∧ Q = -(U * B) := by
  constructor
  · intro hz
    refine ⟨P * (t • J.adjugate), ?_, ?_⟩
    · rw [Matrix.mul_assoc, patchCramer_left J t h, Matrix.mul_one]
    · rw [Matrix.mul_assoc, Matrix.smul_mul]
      exact eq_neg_of_add_eq_zero_right hz
  · rintro ⟨U, rfl, rfl⟩
    rw [Matrix.mul_assoc, patchCramer_identity, h, one_smul, add_neg_cancel]

end Q478.Arith
