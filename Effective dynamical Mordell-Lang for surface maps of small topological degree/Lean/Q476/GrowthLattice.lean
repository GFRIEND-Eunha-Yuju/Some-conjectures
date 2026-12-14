import Mathlib

namespace Q476.Growth

variable {I : Type*} [Fintype I] {r : ℕ}
  {G : Matrix (Fin r) I ℤ} {A B : Matrix (Fin r) (Fin r) ℤ}

/-- The change of generators factors through the rectangular matrix. -/
private theorem natAbs_det_dvd_of_factors
    {Q : Matrix (Fin r) I ℤ} {P : Matrix I (Fin r) ℤ}
    (hQ : A * Q = G) (hP : G * P = B) :
    A.det.natAbs ∣ B.det.natAbs := by
  refine ⟨(Q * P).det.natAbs, ?_⟩
  have factor : B = A * (Q * P) := by
    rw [← Matrix.mul_assoc, hQ, hP]
  rw [factor, Matrix.det_mul, Int.natAbs_mul]

/-- Square integer matrices spanning the same column lattice as G have
equal absolute determinants, including when the lattice has lower rank. -/
theorem natAbs_det_of_generators
    (hA : ∃ (P : Matrix I (Fin r) ℤ) (Q : Matrix (Fin r) I ℤ),
      G * P = A ∧ A * Q = G)
    (hB : ∃ (P : Matrix I (Fin r) ℤ) (Q : Matrix (Fin r) I ℤ),
      G * P = B ∧ B * Q = G) :
    A.det.natAbs = B.det.natAbs := by
  obtain ⟨_, _, fromA, toA⟩ := hA
  obtain ⟨_, _, fromB, toB⟩ := hB
  exact Nat.dvd_antisymm (natAbs_det_dvd_of_factors toA fromB)
    (natAbs_det_dvd_of_factors toB fromA)

end Q476.Growth
