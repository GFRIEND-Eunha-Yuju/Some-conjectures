import Q473.Rank.Generators
import Q473.Rank.IntegralAction

/-! Coordinate matrices of a lattice action and their simultaneous integral generators. -/
noncomputable section

namespace Q473.ModelBridge

open Q473.Rank

variable {R S H J : Type*} [Ring R] [Ring S] [AddCommGroup H] [AddCommGroup J]
  {N I : Type} [Fintype N] [DecidableEq N]

/-- Columns are the coordinates of images of the coordinate vectors. -/
def matrixAction (ρ : R →+* Module.End ℤ H) (h : H ≃ₗ[ℤ] (N → ℤ)) :
    R →+ Matrix N N ℤ where
  toFun r := LinearMap.toMatrix' (h.toLinearMap.comp ((ρ r).comp h.symm.toLinearMap))
  map_zero' := by simp
  map_add' := by
    intro r s
    simp only [map_add, LinearMap.add_comp, LinearMap.comp_add]

theorem matrixAction_mulVec (ρ : R →+* Module.End ℤ H) (h : H ≃ₗ[ℤ] (N → ℤ))
    (r : R) (x : H) :
    (matrixAction ρ h r).mulVec (h x) = h (ρ r x) := by
  change (LinearMap.toMatrix' (h.toLinearMap.comp ((ρ r).comp h.symm.toLinearMap))).mulVec
    (h x) = _
  rw [LinearMap.toMatrix'_mulVec]
  simp

/-- An intertwiner transports the coordinates and the order at the same time. -/
theorem matrixAction_conj (ρ : R →+* Module.End ℤ H) (τ : S →+* Module.End ℤ J)
    (h : H ≃ₗ[ℤ] (N → ℤ)) (e : R ≃+* S) (u : H ≃ₗ[ℤ] J)
    (hu : ∀ r x, u (ρ r x) = τ (e r) (u x)) (r : R) :
    matrixAction τ (u.symm.trans h) (e r) = matrixAction ρ h r := by
  apply congrArg (fun f : Module.End ℤ (N → ℤ) => LinearMap.toMatrix' f)
  apply LinearMap.ext
  intro x
  change h (u.symm (τ (e r) (u (h.symm x)))) = h (ρ r (h.symm x))
  rw [← hu, u.symm_apply_apply]

theorem finBasis_generates (R : Type*) [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R] :
    ∀ r : R, ∃ z : Fin (Module.finrank ℤ R) → ℤ, ∑ s, z s • Module.finBasis ℤ R s = r := by
  intro r
  exact ⟨fun s => (Module.finBasis ℤ R).repr r s, (Module.finBasis ℤ R).sum_repr r⟩

variable [Module.Free ℤ R] [Module.Finite ℤ R]

theorem matrixAction_blocks_linComb (k : Type) [CommRing k]
    (ρ : R →+* Module.End ℤ H) (h : H ≃ₗ[ℤ] (N → ℤ)) (blocks : I → I → R) :
    ∀ i j, ∃ x : Fin (Module.finrank ℤ R) → k, ∀ a b,
      (matrixAction ρ h (blocks i j) a b : k) =
        linComb (fun s => matrixAction ρ h (Module.finBasis ℤ R s)) x a b :=
  blocks_linComb k (matrixAction ρ h) (Module.finBasis ℤ R) (finBasis_generates R) blocks

theorem matrixAction_integralBlockAction [Fintype I] (k : Type) [CommRing k]
    (ρ : R →+* Module.End ℤ H) (h : H ≃ₗ[ℤ] (N → ℤ)) (blocks : I → I → R) :
    ∃ c : I → I → Fin (Module.finrank ℤ R) → k, ∀ x : I × N → k, ∀ p : I × N,
      integralBlockAction (fun s => matrixAction ρ h (Module.finBasis ℤ R s))
        (RingHom.id k) c x p =
          ∑ q : I × N, (matrixAction ρ h (blocks p.1 q.1) p.2 q.2 : k) * x q := by
  choose c hc using matrixAction_blocks_linComb k ρ h blocks
  refine ⟨c, ?_⟩
  intro x p
  rw [integralBlockAction_apply]
  apply Finset.sum_congr rfl
  intro q _
  exact congrArg (fun t : k => t * x q) (hc p.1 q.1 p.2 q.2).symm

end Q473.ModelBridge
