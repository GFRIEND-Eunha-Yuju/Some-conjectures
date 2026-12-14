import Q473.PrimeBridge.Witness
import Q473.PrimeBridge.ModImage
import Q473.PrimeBridge.LevelOne

/-! The prime support bound on geometric points using the integral actions
and the quotient data at level one. -/
namespace Q473.PrimeBridge

open Q473.Rank Q473.ModelBridge Q473.GroupTheory Q473.DepthBridge Q473.Limit

universe u v w z

theorem homology_prime_bound
    {g : ℕ} {ι : Type u} {R H : ι → Type} [∀ i, Ring (R i)] [∀ i, AddCommGroup (H i)]
    [∀ i, Module.Free ℤ (R i)] [∀ i, Module.Finite ℤ (R i)]
    (ρ : ∀ i, R i →+* Module.End ℤ (H i))
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (s : Set ι) (hs : s.Finite)
    (rings : ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j))
    (jz : ∀ j ∈ s, JordanZassenhaus.{u} (R j) (Fin (2*g)))
    (geom : ∀ i, RegularGenerators (fun a : R i => matrixAction (ρ i) (b i) a))
    {J : Type v} (T : J → Type) [∀ j, Ring (T j)]
    [∀ j, Module.Free ℤ (T j)] [∀ j, Module.Finite ℤ (T j)]
    (t : Set J) (ht : t.Finite)
    (products : ∀ i, ∃ j ∈ t, Nonempty (T i ≃+* T j))
    (jzt : ∀ j ∈ t, JordanZassenhaus.{0} ((T j)ᵐᵒᵖ × (T j)ᵐᵒᵖ)
      (Fin (Module.finrank ℤ (T j)))) :
    ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime] (i : ι) (Γ : Type w) [Group Γ]
      (X : Type z) [AddCommGroup X] [SMul Γ X]
      (τ : (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) → Γ →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]),
      (∀ c, StableCorners ρ T i c (modAction (τ c))) →
      ∀ e : (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) →
          (killedBy X p 1 →+ (Fin (2*g) → ZMod (p ^ 1))),
      (∀ c, Function.Injective (e c)) →
      (∀ c (σ : Γ) (x y : killedBy X p 1), σ • (x : X) = (y : X) →
        ((τ c σ).val.map (PadicInt.toZModPow 1)).mulVec (e c x) = e c y) →
      ∀ (x : X), x ≠ 0 → p • x = 0 → ∀ h : ℕ,
        (∀ σ ∈ Subgroup.derivedSeries Γ h, σ • x = x) → p ≤ B := by
  obtain ⟨κ, fin, j, hrep, hsplit⟩ := finite_split_models ρ b s hs rings jz geom
  letI : Fintype κ := fin
  obtain ⟨D, hD, hcorner⟩ := uniform_boundedCorners T t ht products jzt
  obtain ⟨B, hB⟩ := uniform_prime_bound (g := g)
    (S := fun t => Fin (Module.finrank ℤ (R (j t))))
    (fun t => basisMatrices ρ b (j t)) hsplit (D ^ (2 * (2*g*g)))
  refine ⟨B, ?_⟩
  intro p hp i Γ _ X _ _ τ hf e he hrepX x hx hpx h hfix
  obtain ⟨t₀, c, φ, _, hz⟩ := hrep i
  have hexp : ∀ a : R i, ∃ z : Fin (Module.finrank ℤ (R (j t₀))) → ℤ,
      ∀ u v, (matrixAction (ρ i) c a u v : ℤ_[p]) =
        linComb (basisMatrices ρ b (j t₀)) (fun s => (z s : ℤ_[p])) u v := by
    intro a
    obtain ⟨z, _, hz'⟩ := hz a
    exact ⟨z, hz' ℤ_[p]⟩
  have hstable := stableQuotients_of_corners ρ b T j i t₀ c hexp hD hcorner
    (modAction (τ c)) (hf c)
  obtain ⟨v, hv, hσ⟩ := levelOne_fixed_vector (τ c) (e c) (he c) (hrepX c) x hx hpx
  letI : Finite (ModImage (τ c)) := modImage_finite (τ c)
  apply hB p (ModImage (τ c)) (modAction (τ c)) hstable v hv h
  intro u hu
  rw [← Subgroup.map_derivedSeries_eq (modProjection_surjective (τ c)) h] at hu
  obtain ⟨σ, hσ', rfl⟩ := hu
  have hm : modAction (τ c) (modProjection (τ c) σ) =
      (τ c σ).val.map PadicInt.toZMod :=
    Matrix.ext fun a b => modAction_apply (τ c) σ a b
  rw [hm]
  exact hσ σ (hfix σ hσ')

end Q473.PrimeBridge
