import Q473.Main.Claims
import Q473.DepthBridge.Both
import Q473.ModelBridge.Actual
noncomputable section
namespace Q473.Main
open Q473.Variety Q473.ModelBridge Q473.Rank Q473.DepthBridge Q473.Limit
universe v
variable {g d : ℕ} {R H : Member g d → Type}
  [∀ i, Ring (R i)] [∀ i, AddCommGroup (H i)]
  [∀ i, Module.Free ℤ (R i)] [∀ i, Module.Finite ℤ (R i)]
  (ρ : ∀ i, R i →+* Module.End ℤ (H i))
  (Γ : ∀ i : Member g d, Subgroup (Gal i.K))
  (τ : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
    (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) →
      Γ i →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])


theorem both_of_quotients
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
      ((τ i p c z).val.map (PadicInt.toZModPow n)).mulVec (e i p c n hn x) = e i p c n hn y)
    (hc : ComplexComparison g d) :
    (∃ B, Supported g d B) ∧ PrimeClaim g d ∧ ∀ h, CardinalityClaim g d h := by
  have hp := supported_of_all_levels ρ Γ τ b s hs rings jz geom hτ hq e he hrep
  refine ⟨hp, two_claims_of_bounds hc hp ?_⟩
  intro h p hpr
  letI : Fact p.Prime := ⟨hpr⟩
  exact primary_of_tate_quotients ρ Γ τ b s hs rings jz geom hτ hq e he hrep p h

end Q473.Main
