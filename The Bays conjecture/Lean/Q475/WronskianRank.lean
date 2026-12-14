import Q475.DenominatorBase

namespace Q475

/-- A vector annihilating all support differences vanishes when those
differences span the rational coordinate space. -/
theorem blockDifferences_zero {n : ℕ} (B : Finset (ExpBlock n))
    (hspan : Submodule.span ℚ (blockDifferences B) = ⊤) (z : Fin n → ℤ)
    (hz : ∀ b ∈ B, ∀ u ∈ b.support, ∀ w ∈ b.support,
      ∑ i, (u i - w i) * z i = 0) : z = 0 := by
  have hann (v : Fin n → ℚ) (hv : v ∈ Submodule.span ℚ (blockDifferences B)) :
      dotProduct v (fun i => (z i : ℚ)) = 0 := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, u, hu, w, hw, rfl⟩ := hx
      simpa only [dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_zero] using
        congrArg (fun a : ℤ => (a : ℚ)) (hz b hb u hu w hw)
    | zero => exact zero_dotProduct _
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  funext i
  have hi := hann (Pi.single i 1) (by rw [hspan]; exact Submodule.mem_top)
  rw [single_one_dotProduct] at hi
  exact Int.cast_eq_zero.mp hi

end Q475
