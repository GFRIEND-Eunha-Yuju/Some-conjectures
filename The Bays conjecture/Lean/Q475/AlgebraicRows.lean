import Q475.AlgebraicSupport
import Q475.LaurentRows
import Q475.LatticeLog

namespace Q475

variable {n r : ℕ}

theorem AlgebraicSupport.on_finset (H : AlgebraicSupport)
    (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0) (ha : ∀ t, IsAlgebraic ℚ (α t))
    (hi : ∀ z : Fin r → ℤ, (∏ t, α t ^ z t) = 1 → ∀ t, z t = 0)
    (ζ : (Fin n → ℤ) → ℂ) (S : Finset (Fin n → ℤ))
    (p : (Fin n → ℤ) → Polynomial ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℤ) (m : (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ)),
      (∑ v ∈ S, (p v).eval (d : ℂ) * (ζ v * ∏ t, α t ^ (m v t))) = 0 →
      (∀ R : Finset (Fin n → ℤ), R ⊂ S → R.Nonempty →
        (∑ v ∈ R, (p v).eval (d : ℂ) * (ζ v * ∏ t, α t ^ (m v t))) ≠ 0) →
      ∀ v ∈ S, ∀ w ∈ S, ‖m (v - w)‖ ≤ C * Real.log (2 + ‖d‖) := by
  classical
  let q := fun a : ↥S => p a.val * Polynomial.C (ζ a.val)
  obtain ⟨C,hC,hbound⟩ := H α hα ha hi (↥S) q
  refine ⟨C, hC, ?_⟩
  intro d m he hmin v hv w hw
  rw [map_sub]
  refine hbound d (fun a => m a.val) ?_ ?_ ⟨v,hv⟩ ⟨w,hw⟩
  · rw [← Finset.sum_attach S (fun a => (p a).eval (d : ℂ) * (ζ a * ∏ t, α t ^ (m a t)))] at he
    simpa only [q, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc, Finset.univ_eq_attach] using he
  · intro R hR hproper
    have hs : R.image Subtype.val ⊂ S := by
      refine ⟨fun a h => ?_, fun h => hproper ?_⟩
      · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h
        exact b.property
      · apply Finset.eq_univ_of_forall
        intro b
        obtain ⟨a,ha',hab⟩ := Finset.mem_image.mp (h b.property)
        exact (Subtype.ext hab : a = b) ▸ ha'
    have h := hmin _ hs (hR.image _)
    rw [Finset.sum_image Subtype.val_injective.injOn] at h
    simpa only [q, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc] using h

/-- A coordinate of a fixed row is bounded linearly by the generator rows,
so its logarithm is controlled by their common logarithmic scale. -/
theorem row_log_scale {s : ℕ} (L : Submodule ℤ (Fin n → ℤ))
    (g : Fin s → Fin n → ℤ) (hg : L = Submodule.span ℤ (Set.range g))
    (u : Fin n → ℤ) (hu : u ∈ L) (j : Fin r) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m : (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ),
      Real.log (2 + ‖m u j‖) ≤ A * Real.log (2 + ‖fun k => m (g k)‖) := by
  obtain ⟨f,K,hf,hK,hbound⟩ := laurent_rows (r := r) L g hg
  obtain ⟨A,hA,hs⟩ := lattice_log_bound (K u + 1) (by linarith [hK u]) 1
  refine ⟨A, hA, fun m => ?_⟩
  let b := fun k => m (g k)
  have h : ‖m u j‖ ≤ K u * ‖b‖ := by
    refine (norm_le_pi_norm (m u) j).trans ?_
    rw [← hf u hu m]
    exact hbound u b
  have hle : 2 + ‖m u j‖ ≤ (K u + 1) * (2 + ‖b‖)^1 := by
    rw [pow_one]
    linarith [hK u, norm_nonneg b]
  have hb := hs _ _ (norm_nonneg b) hle
  rwa [max_eq_right (by linarith [norm_nonneg (m u j)] : 1 ≤ 2 + ‖m u j‖)] at hb

end Q475
