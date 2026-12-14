import Q473.PrimeBridge.Open
import Q473.PrimeBridge.Final
import Q473.DepthBridge.Concrete
import Q473.Main.Family

namespace Q473.PrimeBridge
open Q473.Main Q473.ModelBridge Q473.Rank Q473.GroupTheory Q473.DepthBridge Q473.Limit

universe v

variable {g d : ℕ} {R H : Member g d → Type}
  [∀ i, Ring (R i)] [∀ i, AddCommGroup (H i)]
  [∀ i, Module.Free ℤ (R i)] [∀ i, Module.Finite ℤ (R i)]
  (ρ : ∀ i, R i →+* Module.End ℤ (H i))
  {J : Type v} (T : J → Type) [∀ j, Ring (T j)]
  (Γ : ∀ i : Member g d, Subgroup (Gal i.K))

/-- Only positive powers of bounded size and open subgroups of bounded
index are used. The Tate comparison is shared with the fixed-prime argument. -/
def TateFirstLevels
    (τ : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
      (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) →
        Γ i →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) : Prop :=
  ∀ (i : Member g d) (p : ℕ) [Fact p.Prime] (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)),
  ∀ V : Subgroup (Γ i), IsOpen (V : Set (Γ i)) → 0 < V.index →
    V.index ≤ solvableLineBound (2*g) →
    ∀ r : ℕ, 0 < r → r ≤ 2*g →
    letI := padicBlockAction p (Fin (2*g))
      (Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) r
    ∀ W : Submodule (ZMod p) (Fin r × Fin (2*g) → ZMod p),
      (∀ z ∈ V, Set.MapsTo (τ i p c z • ·) (firstLevel W) (firstLevel W)) →
      ∃ j, TateQuotient (ρ i) c (firstLevel W) 1 (r*g) (T j)

theorem supported_of_tate_quotients
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (s : Set (Member g d)) (hs : s.Finite)
    (rings : ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j))
    (jz : ∀ j ∈ s, JordanZassenhaus.{1} (R j) (Fin (2*g)))
    (geom : ∀ i, RegularGenerators (fun a : R i => matrixAction (ρ i) (b i) a))
    [∀ j, Module.Free ℤ (T j)] [∀ j, Module.Finite ℤ (T j)]
    (t : Set J) (ht : t.Finite)
    (products : ∀ i, ∃ j ∈ t, Nonempty (T i ≃+* T j))
    (jzt : ∀ j ∈ t, JordanZassenhaus.{0} ((T j)ᵐᵒᵖ × (T j)ᵐᵒᵖ)
      (Fin (Module.finrank ℤ (T j))))
    (τ : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
      (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) →
        Γ i →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    (hτ : ∀ i (p : ℕ) [Fact p.Prime] c, Continuous (τ i p c))
    (hq : TateFirstLevels ρ T Γ τ)
    (e : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
      (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) →
      ∀ n : ℕ, 0 < n → (killedBy i.variety.Points p n →+ (Fin (2*g) → ZMod (p ^ n))))
    (he : ∀ i (p : ℕ) [Fact p.Prime] c n hn, Function.Injective (e i p c n hn))
    (hrep : ∀ i (p : ℕ) [Fact p.Prime] c n hn (z : Γ i) (x y : killedBy i.variety.Points p n),
      z • (x : i.variety.Points) = (y : i.variety.Points) →
      ((τ i p c z).val.map (PadicInt.toZModPow n)).mulVec (e i p c n hn x) = e i p c n hn y) :
    ∃ B, Supported g d B := by
  obtain ⟨B, hB⟩ := homology_prime_bound ρ b s hs rings jz geom T t ht products jzt
  refine ⟨B, ?_⟩
  intro i p hp x hx hk h hf
  letI : Fact p.Prime := ⟨hp⟩
  refine hB p i (Γ i) i.variety.Points (τ i p) ?_ (fun c => e i p c 1 Nat.zero_lt_one)
    (fun c => he i p c 1 Nat.zero_lt_one) (fun c => hrep i p c 1 Nat.zero_lt_one)
    x hx hk h ?_
  · intro c
    apply stableCorners_of_open ρ T i c (τ i p c) (hτ i p c)
    intro V ho hpos hindex r hr hr'
    intro W hW
    obtain ⟨j, hj⟩ := hq i p c V ho hpos hindex r hr hr' W hW
    exact ⟨j, hj.toCornerQuotient⟩
  · intro z hz
    exact hf z.val (Subgroup.map_derivedSeries_le_derivedSeries
      (Γ i).subtype h ⟨z, hz, rfl⟩)

end Q473.PrimeBridge
