import Q473.PrimeBridge.Preimage
import Q473.PrimeBridge.StableLift

/-! The first-level quotient is needed only over an open subgroup of the
original acting group, of the same index as the stabilizer in the finite image. -/
namespace Q473.PrimeBridge

open Q473.Rank Q473.DepthBridge Q473.GroupTheory Q473.Limit

variable {p g : ℕ} [Fact p.Prime] {ι : Type*} {R H : ι → Type}
    [∀ i, Ring (R i)] [∀ i, AddCommGroup (H i)]
    (ρ : ∀ i, R i →+* Module.End ℤ (H i))
    {J : Type*} (T : J → Type) [∀ j, Ring (T j)]
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

def OpenCorners (i : ι) (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (τ : Γ →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) : Prop :=
  ∀ V : Subgroup Γ, IsOpen (V : Set Γ) → 0 < V.index →
    V.index ≤ solvableLineBound (2*g) →
    ∀ r : ℕ, 0 < r → r ≤ 2*g →
    letI := padicBlockAction p (Fin (2*g))
      (Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) r
    ∀ W : Submodule (ZMod p) (Fin r × Fin (2*g) → ZMod p),
      (∀ z ∈ V, Set.MapsTo (τ z • ·) (firstLevel W) (firstLevel W)) →
      ∃ j, CornerQuotient (ρ i) c (firstLevel W) 1 (r*g) (T j)

theorem stableCorners_of_open (i : ι) (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (τ : Γ →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    (hτ : Continuous τ) (hf : OpenCorners ρ T i c τ) :
    StableCorners ρ T i c (modAction τ) := by
  intro U hU r hr hr' W hW
  letI : Finite (ModImage τ) := modImage_finite τ
  have hpos : 0 < U.index := U.index_pos
  refine hf (U.comap (modProjection τ)) (modPreimage_isOpen τ hτ U) ?_ ?_ r hr hr' W ?_
  · rwa [modPreimage_index]
  · rwa [modPreimage_index]
  · exact firstLevel_stable τ U W hW

end Q473.PrimeBridge
