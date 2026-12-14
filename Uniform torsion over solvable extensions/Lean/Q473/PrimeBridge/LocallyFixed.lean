import Mathlib
import Q473.DepthBridge.Primary

/-! Open point stabilizers imply local constancy of every finite-level matrix. -/

namespace Q473.PrimeBridge

open Q473.DepthBridge Filter Topology

universe u v w

/-- Lift one standard basis vector at a time. The stabilizer of its lift
controls the corresponding matrix column on a neighborhood of each group element. -/
theorem eventually_level_matrix_eq {p : ℕ} [Fact p.Prime]
    {N : Type u} {Γ : Type v} {X : Type w} [Fintype N] [DecidableEq N]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [AddCommGroup X] [MulAction Γ X]
    (τ : Γ →* Matrix.GeneralLinearGroup N ℤ_[p]) (n : ℕ)
    (e : killedBy X p n →+ (N → ZMod (p ^ n))) (hs : Function.Surjective e)
    (ho : ∀ x : X, IsOpen {z : Γ | z • x = x})
    (hrep : ∀ (z : Γ) (x y : killedBy X p n), z • (x : X) = (y : X) →
      ((τ z).val.map (PadicInt.toZModPow n)).mulVec (e x) = e y)
    (z : Γ) : ∀ᶠ y in 𝓝 z, (τ y).val.map (PadicInt.toZModPow n) =
      (τ z).val.map (PadicInt.toZModPow n) := by
  let ρ : Γ →* Matrix.GeneralLinearGroup N (ZMod (p ^ n)) :=
    (Matrix.GeneralLinearGroup.map (n := N) (PadicInt.toZModPow (p := p) n)).comp τ
  have hcolumn (i : N) : ∀ᶠ y in 𝓝 z,
      (ρ y).val.mulVec (Pi.single i 1) = (ρ z).val.mulVec (Pi.single i 1) := by
    obtain ⟨x, hx⟩ := hs (Pi.single i 1)
    have hopen : IsOpen {y : Γ | (z⁻¹ * y) • (x : X) = (x : X)} :=
      (ho (x : X)).preimage
        (show Continuous (fun y : Γ => z⁻¹ * y) from continuous_const.mul continuous_id)
    have hz : z ∈ {y : Γ | (z⁻¹ * y) • (x : X) = (x : X)} := by
      change (z⁻¹ * z) • (x : X) = (x : X)
      rw [inv_mul_cancel, one_smul]
    filter_upwards [hopen.mem_nhds hz] with y hy
    have hfix : (ρ (z⁻¹ * y)).val.mulVec (e x) = e x := hrep (z⁻¹ * y) x x hy
    rw [hx] at hfix
    have hmul : (ρ y).val = (ρ z).val * (ρ (z⁻¹ * y)).val := by
      change (ρ y).val = (ρ z * ρ (z⁻¹ * y)).val
      rw [← map_mul, mul_inv_cancel_left]
    rw [hmul, ← Matrix.mulVec_mulVec, hfix]
  change ∀ᶠ y in 𝓝 z, (ρ y).val = (ρ z).val
  filter_upwards [eventually_all.mpr hcolumn] with y hy
  apply Matrix.ext
  intro a b
  have hb := hy b
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hb
  exact congrFun hb a

end Q473.PrimeBridge
