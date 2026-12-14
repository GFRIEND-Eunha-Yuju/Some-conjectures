import Q473.PrimeBridge.Corners
import Q473.PrimeBridge.ZeroPower
import Q473.DepthBridge.Quotient
import Q473.ModelBridge.Homology

/-! The first level of the same integral quotient data as in the fixed-prime argument. -/
namespace Q473.PrimeBridge

open Q473.Rank Q473.ModelBridge Q473.GroupTheory Q473.DepthBridge Q473.Limit

universe u v

section First

variable {p : ℕ} [Fact p.Prime] {N I R H : Type} [Fintype N] [DecidableEq N]
  [Fintype I] [Ring R] [AddCommGroup H]

def firstLevel (W : Submodule (ZMod p) (I × N → ZMod p)) :
    Set ↥(padicLattice p (I × N)) :=
  {t | (fun i => PadicInt.toZMod ((padicLatticeEquiv p (I × N)).symm t i)) ∈ W}

theorem firstLevel_quotient {T : Type} [Ring T] {g B : ℕ}
    {ρ : R →+* Module.End ℤ H} {b : H ≃ₗ[ℤ] (N → ℤ)}
    (W : Submodule (ZMod p) (I × N → ZMod p))
    (w : CornerQuotient ρ b (firstLevel W) 1 (Fintype.card I * g) T)
    (hB : BoundedCorners T B) (hr : Fintype.card I ≤ 2*g) :
    GeometricQuotient ρ b (B ^ (2 * (2*g*g))) W := by
  obtain ⟨M, hM, hTM, e, q, q', F, D, hq, htors, hcomp, hk, hdegree, hblocks⟩ := w
  letI : AddCommGroup M := hM
  letI : Module T M := hTM
  rw [pow_one] at hq
  refine geometricQuotient_of_boundedCorners (M := M) ρ b W hB
    e q q' hq ?_ F D hcomp ?_ hdegree hblocks
  · intro n hn
    obtain ⟨hf, hc⟩ := htors n hn
    exact ⟨hf, hc.trans (Nat.pow_le_pow_right hn
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right g hr)))⟩
  · intro x
    simpa only [firstLevel, Set.mem_setOf_eq, Equiv.symm_apply_apply] using hk x

end First

variable {p : ℕ} [Fact p.Prime] {g : ℕ} {ι : Type u} {R H : ι → Type} [∀ i, Ring (R i)]
  [∀ i, AddCommGroup (H i)] [∀ i, Module.Free ℤ (R i)] [∀ i, Module.Finite ℤ (R i)]
  (ρ : ∀ i, R i →+* Module.End ℤ (H i))
  (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
  {J : Type v} (T : J → Type) [∀ j, Ring (T j)] {G : Type} [Group G]

def StableCorners (i : ι) (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (τ : G →* Matrix (Fin (2*g)) (Fin (2*g)) (ZMod p)) : Prop :=
  ∀ U : Subgroup G, U.index ≤ solvableLineBound (2*g) →
    ∀ r : ℕ, 0 < r → r ≤ 2*g →
    ∀ W : Submodule (ZMod p) (Fin r × Fin (2*g) → ZMod p),
    (∀ u ∈ U, Set.MapsTo (diagonalBlocks (I := Fin r) (τ u))
      (W : Set (Fin r × Fin (2*g) → ZMod p)) (W : Set (Fin r × Fin (2*g) → ZMod p))) →
      ∃ j, CornerQuotient (ρ i) c (firstLevel W) 1 (r*g) (T j)

theorem stableQuotients_of_corners {κ : Type} (j : κ → ι)
    (i : ι) (t : κ) (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (hexp : ∀ x : R i, ∃ z : Fin (Module.finrank ℤ (R (j t))) → ℤ,
      ∀ a d : Fin (2*g), (matrixAction (ρ i) c x a d : ℤ_[p]) =
        linComb (basisMatrices ρ b (j t)) (fun s => (z s : ℤ_[p])) a d)
    {B : ℕ} (hpos : 0 < B) (hB : ∀ y, BoundedCorners (T y) B)
    (τ : G →* Matrix (Fin (2*g)) (Fin (2*g)) (ZMod p)) (hf : StableCorners ρ T i c τ) :
    StableQuotients (S := fun u => Fin (Module.finrank ℤ (R (j u))))
      (fun u => basisMatrices ρ b (j u)) (B ^ (2 * (2*g*g))) τ := by
  intro U hU
  refine ⟨t, τ, 1, 1, one_mul _, fun _ _ => by rw [one_mul, mul_one], ?_⟩
  intro r hr W hW
  by_cases hzero : r = 0
  · subst r
    exact quotientData_zero_power _ _ (pow_pos hpos _) W
  have hr' : r ≤ 2*g := by simpa only [Fintype.card_fin] using hr
  obtain ⟨y, hy⟩ := hf U (by simpa only [Fintype.card_fin] using hU)
    r (Nat.pos_of_ne_zero hzero) hr' W hW
  have hy' : CornerQuotient (ρ i) c (firstLevel W) 1 (Fintype.card (Fin r)*g) (T y) := by
    simpa only [Fintype.card_fin] using hy
  exact quotientData_of_integral_expansion ρ b c hexp _ W
    (firstLevel_quotient W hy' (hB y) (by simpa only [Fintype.card_fin] using hr'))

end Q473.PrimeBridge
