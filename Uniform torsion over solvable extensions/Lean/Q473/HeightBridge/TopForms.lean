import Q473.HeightBridge.Transition
import Q473.HeightBridge.LineBundle

open Module
namespace Q473.Height

section
variable {I R F M N : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] [Field F] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module F N]

theorem tuple_transition_det (φ : R →+* F) (μ : M →+ N)
    (hμ : ∀ r m, μ (r • m) = φ r • μ m)
    (β : Basis I F N) (a : I → M) (b : Basis I R M) :
    β.det (fun i => μ (a i)) = β.det (fun i => μ (b i)) * φ (b.det a) := by
  have hm : β.toMatrix (fun i => μ (a i)) =
      β.toMatrix (fun i => μ (b i)) * (b.toMatrix a).map φ := by
    ext i j
    rw [Matrix.mul_apply]
    change β.coord i (μ (a j)) = ∑ t, β.coord i (μ (b t)) * φ (b.repr (a j) t)
    conv_lhs => rw [← b.sum_repr (a j)]
    simp only [map_sum, hμ, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [β.det_apply, β.det_apply, hm, Matrix.det_mul, b.det_apply, φ.map_det,
    RingHom.mapMatrix_apply]


theorem regular_coefficient_of_frame (φ : R →+* F) (μ : M →+ N)
    (hμ : ∀ r m, μ (r • m) = φ r • μ m)
    (β : Basis I F N) (a : I → M) (b : Basis I R M)
    {J : F} (hne : J ≠ 0) (hj : J = β.det (fun i => μ (b i)))
    (c : R) (m : ℕ) :
    φ c * (β.det (fun i => μ (a i))) ^ m / J ^ m ∈ φ.range := by
  refine ⟨c * b.det a ^ m, ?_⟩
  rw [map_mul, map_pow, tuple_transition_det φ μ hμ β a b, ← hj, mul_pow]
  apply (eq_div_iff (pow_ne_zero m hne)).mpr
  ring

theorem det_on_mapped_basis (β : Basis I F N)
    {N' : Type*} [AddCommGroup N'] [Module F N'] (e : N ≃ₗ[F] N') (a : I → N) :
    (β.map e).det (fun i => e (a i)) = β.det a := by
  rw [Basis.det_apply, Basis.det_apply]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply]

end

end Q473.Height
