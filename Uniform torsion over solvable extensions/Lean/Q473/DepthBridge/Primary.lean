import Mathlib
import Q473.DepthBridge.FiniteModels
import Q473.DepthBridge.Torsion

namespace Q473.DepthBridge

open Q473.Limit Q473.Rank

universe u v

/-- The subgroup annihilated by a given prime power. -/
def killedBy (X : Type v) [AddCommGroup X] (p n : ℕ) : AddSubgroup X where
  carrier := {x | (p ^ n) • x = 0}
  zero_mem' := smul_zero _
  add_mem' := by
    intro x y hx hy
    change (p ^ n) • x = 0 at hx
    change (p ^ n) • y = 0 at hy
    change (p ^ n) • (x + y) = 0
    rw [smul_add, hx, hy, zero_add]
  neg_mem' := by
    intro x hx
    change (p ^ n) • x = 0 at hx
    change (p ^ n) • (-x) = 0
    rw [smul_neg, hx, neg_zero]

variable {p g : ℕ} [Fact p.Prime]

/-- The exponent is uniform even when the Galois group and the underlying
torsion group vary. Only additive injectivity and equivariance of the
positive-level coordinate maps are required. -/
theorem uniform_primary_exponent {T : Type} [Fintype T] {σ : T → Type}
    [∀ t, Fintype (σ t)] (A : ∀ t, σ t → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ)
    (hsplit : ∀ t (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (y : σ t → F),
      HasRepeatedBlocks (linComb (A t) y))
    (family : T → Set (Subgroup (Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p])))
    (hiso : ∀ t, IsogenyBounds (A t) (family t)) (h : ℕ) :
    ∃ B : ℕ, ∀ (Γ : Type u) [Group Γ] (X : Type v) [AddCommGroup X] [SMul Γ X]
      (ρ : Γ →* Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p]),
      (∃ t, ρ.range ∈ family t) →
      ∀ e : ∀ n : ℕ, 0 < n → (killedBy X p n →+ (Fin (2 * g) → ZMod (p ^ n))),
      (∀ n hn, Function.Injective (e n hn)) →
      (∀ n hn (z : Γ) (x y : killedBy X p n), z • (x : X) = (y : X) →
        ((ρ z).val.map (PadicInt.toZModPow n)).mulVec (e n hn x) = e n hn y) →
      ∀ (k : ℕ) (x : X), (∀ z ∈ Subgroup.derivedSeries Γ h, z • x = x) →
        (p ^ k) • x = 0 → (p ^ B) • x = 0 := by
  obtain ⟨B, hb⟩ := uniform_finite_models_depth A hsplit family hiso h
  refine ⟨B, ?_⟩
  intro Γ _ X _ _ ρ hfamily e he hrep k x hfix hk
  obtain ⟨t, ht⟩ := hfamily
  refine primary_nsmul_eq_zero_of_fixed_level_bound (Fact.out : p.Prime)
    (Subgroup.derivedSeries Γ h) (killedBy X p) (fun _ _ _ hx => hx) e he
    (fun n z v => ((ρ z).val.map (PadicInt.toZModPow n)).mulVec v)
    hrep ?_ x hfix hk
  intro n _ v hv hf
  refine hb t ρ.range ht n v hv ?_
  intro z hz
  obtain ⟨y, hy, rfl⟩ :=
    Subgroup.derivedSeries_le_map_derivedSeries ρ.rangeRestrict_surjective h hz
  exact hf y hy

end Q473.DepthBridge
