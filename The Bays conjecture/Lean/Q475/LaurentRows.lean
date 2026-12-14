import Mathlib

namespace Q475

/-- Recover each row in the integer span from the generator rows. The bound
depends on the chosen row and generators, uniformly in the input matrix. -/
theorem laurent_rows {n s r : ℕ} (L : Submodule ℤ (Fin n → ℤ)) (g : Fin s → Fin n → ℤ)
    (hg : L = Submodule.span ℤ (Set.range g)) :
    ∃ (f : (Fin n → ℤ) → ((Fin s → Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ))) (K : (Fin n → ℤ) → ℝ),
      (∀ v ∈ L, ∀ m : (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ), f v (fun k => m (g k)) = m v) ∧
      (∀ v, 0 ≤ K v) ∧ (∀ v b, ‖f v b‖ ≤ K v * ‖b‖) := by
  classical
  subst L
  have rows : ∀ v : Fin n → ℤ, ∃ (f : (Fin s → Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ)) (K : ℝ),
      (v ∈ Submodule.span ℤ (Set.range g) →
        ∀ m : (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ), f (fun k => m (g k)) = m v) ∧
      0 ≤ K ∧ ∀ b, ‖f b‖ ≤ K * ‖b‖ := by
    intro v
    by_cases hv : v ∈ Submodule.span ℤ (Set.range g)
    · induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        refine ⟨LinearMap.proj i, 1, fun _ _ => rfl, zero_le_one, ?_⟩
        intro b
        rw [one_mul]
        exact norm_le_pi_norm b i
      | zero =>
        exact ⟨0, 0, fun _ m => (map_zero m).symm, le_rfl, by simp⟩
      | add x y hx hy ihx ihy =>
        obtain ⟨f, K, hf, hK, hfb⟩ := ihx
        obtain ⟨j, H, hj, hH, hjb⟩ := ihy
        refine ⟨f + j, K + H, ?_, add_nonneg hK hH, ?_⟩
        · intro _ m
          rw [LinearMap.add_apply, hf hx m, hj hy m, map_add]
        · intro b
          rw [LinearMap.add_apply, add_mul]
          exact (norm_add_le _ _).trans (add_le_add (hfb b) (hjb b))
      | smul a x hx ih =>
        obtain ⟨f, K, hf, hK, hfb⟩ := ih
        refine ⟨a • f, ‖a‖ * K, ?_, mul_nonneg (norm_nonneg _) hK, ?_⟩
        · intro _ m
          rw [LinearMap.smul_apply, hf hx m, map_smul]
        · intro b
          rw [LinearMap.smul_apply, mul_assoc]
          exact (norm_zsmul_le a (f b)).trans (mul_le_mul_of_nonneg_left (hfb b) (norm_nonneg a))
    · exact ⟨0, 0, fun h => (hv h).elim, le_rfl, by simp⟩
  choose f K h using rows
  exact ⟨f, K, fun v => (h v).1, fun v => (h v).2.1, fun v => (h v).2.2⟩

end Q475
