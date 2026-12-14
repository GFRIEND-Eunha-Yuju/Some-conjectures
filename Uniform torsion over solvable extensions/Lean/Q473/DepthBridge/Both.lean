import Q473.DepthBridge.Family
import Q473.DepthBridge.LevelOne
import Q473.PrimeBridge.Support

/-! The same product orders and Tate maps also bound the prime support. -/

namespace Q473.DepthBridge

open Q473.PrimeBridge Q473.GroupTheory Q473.Main Q473.ModelBridge Q473.Rank Q473.Limit

universe v

variable {g d : ℕ} {R H : Member g d → Type}
  [∀ i, Ring (R i)] [∀ i, AddCommGroup (H i)]
  [∀ i, Module.Free ℤ (R i)] [∀ i, Module.Finite ℤ (R i)]
  (ρ : ∀ i, R i →+* Module.End ℤ (H i))
  (Γ : ∀ i : Member g d, Subgroup (Gal i.K))
  (τ : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
    (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) →
      Γ i →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])

theorem supported_of_all_levels
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (s : Set (Member g d)) (hs : s.Finite)
    (rings : ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j))
    (jz : ∀ j ∈ s, JordanZassenhaus.{1} (R j) (Fin (2*g)))
    (geom : ∀ i, RegularGenerators (fun a : R i => matrixAction (ρ i) (b i) a))
    (hτ : ∀ i (p : ℕ) [Fact p.Prime] c, Continuous (τ i p c))
    (hq : TateAllLevels.{v} ρ Γ τ)
    (e : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
      (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) → ∀ n : ℕ, 0 < n →
      (killedBy i.variety.Points p n →+ (Fin (2*g) → ZMod (p ^ n))))
    (he : ∀ i (p : ℕ) [Fact p.Prime] c n hn, Function.Injective (e i p c n hn))
    (hrep : ∀ i (p : ℕ) [Fact p.Prime] c n hn (z : Γ i)
      (x y : killedBy i.variety.Points p n),
      z • (x : i.variety.Points) = (y : i.variety.Points) →
      ((τ i p c z).val.map (PadicInt.toZModPow n)).mulVec (e i p c n hn x) = e i p c n hn y) :
    ∃ B, Supported g d B := by
  obtain ⟨J, T, hT, hf, hfin, t, ht, products, jzt, hquot⟩ :=
    hq (2*g+1) (solvableLineBound (2*g)+1) (Nat.succ_pos _) (Nat.succ_pos _)
  letI : ∀ j, Ring (T j) := hT
  letI : ∀ j, Module.Free ℤ (T j) := hf
  letI : ∀ j, Module.Finite ℤ (T j) := hfin
  refine Q473.PrimeBridge.supported_of_tate_quotients ρ T Γ b s hs rings jz geom
    t ht products jzt τ hτ ?_ e he hrep
  intro i p hp c V ho hpos hindex r hr hr'
  intro W hW
  exact hquot i p c V ho hpos (hindex.trans (Nat.le_succ _)) r hr
    (hr'.trans (Nat.le_succ _)) 1 Nat.zero_lt_one (firstLevel W)
    (exists_firstLevelKernel W) hW

end Q473.DepthBridge
