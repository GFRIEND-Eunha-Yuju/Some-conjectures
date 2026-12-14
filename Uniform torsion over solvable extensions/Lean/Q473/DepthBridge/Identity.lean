import Q473.ModelBridge.Coordinates

/-! The integral basis of the order represents the identity on every power. -/

namespace Q473.DepthBridge

open Q473.ModelBridge Q473.Rank

theorem basis_block_identity {p : ℕ} [Fact p.Prime] {N R H : Type}
    [Ring R] [AddCommGroup H] [Module.Free ℤ R] [Module.Finite ℤ R]
    [Fintype N] [DecidableEq N] (ρ : R →+* Module.End ℤ H)
    (h : H ≃ₗ[ℤ] (N → ℤ)) (r : ℕ) :
    ∃ c : Fin r → Fin r → Fin (Module.finrank ℤ R) → ℤ_[p], ∀ x,
      integralBlockAction (fun s => matrixAction ρ h (Module.finBasis ℤ R s))
        (RingHom.id ℤ_[p]) c x = x := by
  have hunit : matrixAction ρ h (1 : R) = 1 := by
    change LinearMap.toMatrix' (h.toLinearMap.comp ((ρ 1).comp h.symm.toLinearMap)) = 1
    have hid : h.toLinearMap.comp ((ρ 1).comp h.symm.toLinearMap) = LinearMap.id := by
      rw [map_one]
      apply LinearMap.ext
      intro x
      exact h.apply_symm_apply x
    rw [hid, LinearMap.toMatrix'_id]
  obtain ⟨c, hc⟩ := matrixAction_integralBlockAction ℤ_[p] ρ h
    (fun i j : Fin r => if i = j then (1 : R) else 0)
  refine ⟨c, ?_⟩
  intro x
  funext z
  rw [hc, Finset.sum_eq_single z]
  · simp [hunit, Matrix.one_apply]
  · intro q _ hq
    by_cases hi : z.1 = q.1
    · have hj : z.2 ≠ q.2 := fun e => hq (Prod.ext hi e).symm
      simp [hi, hunit, Matrix.one_apply, hj]
    · simp [hi]
  · simp

end Q473.DepthBridge
