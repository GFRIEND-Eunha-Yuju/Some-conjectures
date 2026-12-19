import Mathlib

namespace Bridge434.Jac

theorem exists_right_inverse_of_minor {K r σ : Type*} [Field K]
    [Fintype r] [DecidableEq r] [Fintype σ] [DecidableEq σ]
    (G : Matrix r σ K) (h : ∃ a : r → σ, (G.submatrix id a).det ≠ 0) :
    ∃ R : Matrix σ r K, G * R = 1 := by
  obtain ⟨a, ha⟩ := h
  let P : Matrix σ r K := Matrix.of fun i j => if i = a j then 1 else 0
  have hp : G * P = G.submatrix id a := by
    ext i j
    simp [Matrix.mul_apply, P]
  refine ⟨P * (G.submatrix id a)⁻¹, ?_⟩
  rw [← Matrix.mul_assoc, hp]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha)

end Bridge434.Jac
