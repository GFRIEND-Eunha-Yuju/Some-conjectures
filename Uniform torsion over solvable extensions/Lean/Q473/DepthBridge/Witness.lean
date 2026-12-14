import Q473.DepthBridge.Homology
import Q473.DepthBridge.Quotient

/-! Uniform depth from actual quotient witnesses and finitely many product orders. -/
namespace Q473.DepthBridge

open Q473.Limit Q473.Rank Q473.ModelBridge

universe u v w z

variable {p g : ℕ} [Fact p.Prime] {ι : Type u}
    {R H : ι → Type} [∀ i, Ring (R i)] [∀ i, AddCommGroup (H i)]
    [∀ i, Module.Free ℤ (R i)] [∀ i, Module.Finite ℤ (R i)]
    {Γ : ι → Type v} [∀ i, Group (Γ i)]
    {X : ι → Type w} [∀ i, AddCommGroup (X i)] [∀ i, SMul (Γ i) (X i)]

def CornerWitnesses (ρ : ∀ i, R i →+* Module.End ℤ (H i))
    (τ : ∀ i, (H i ≃ₗ[ℤ] (Fin (2 * g) → ℤ)) →
      Γ i →* Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p]) : Prop :=
  ∀ r B : ℕ, 0 < r → 0 < B →
    letI := padicBlockAction p (Fin (2 * g))
      (Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p]) r
    ∃ (J : Type z) (T : J → Type) (_ : ∀ j, Ring (T j))
      (_ : ∀ j, Module.Free ℤ (T j)) (_ : ∀ j, Module.Finite ℤ (T j))
      (s : Set J), s.Finite ∧
      (∀ j, ∃ l ∈ s, Nonempty (T j ≃+* T l)) ∧
      (∀ l ∈ s, JordanZassenhaus.{0} ((T l)ᵐᵒᵖ × (T l)ᵐᵒᵖ)
        (Fin (Module.finrank ℤ (T l)))) ∧
      ∀ (i : ι) (c : H i ≃ₗ[ℤ] (Fin (2 * g) → ℤ))
      (U : Subgroup (Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p])),
      U ≤ (τ i c).range →
      0 < U.relIndex (τ i c).range → U.relIndex (τ i c).range ≤ B →
      IsOpen ((U.comap (τ i c).range.subtype : Subgroup (τ i c).range) :
        Set (τ i c).range) →
      ∀ (W : Submodule ℚ_[p] (Fin r × Fin (2 * g) → ℚ_[p])) (k : ℕ), 0 < k →
      let S := thickening (padicLattice p (Fin r × Fin (2 * g))) W (p : ℚ_[p]) k
      (∀ z ∈ U, Set.MapsTo (z • ·) S S) →
      ∃ j, CornerQuotient (ρ i) c S k (r * g) (T j)

theorem CornerWitnesses.isogenyBounds
    {ρ : ∀ i, R i →+* Module.End ℤ (H i)}
    {τ : ∀ i, (H i ≃ₗ[ℤ] (Fin (2 * g) → ℤ)) →
      Γ i →* Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p]}
    (h : CornerWitnesses.{u,v,z} ρ τ) : HomologyIsogenyBounds ρ τ := by
  intro r B hr hB
  obtain ⟨J, T, hT, hfree, hfinite, s, hs, rings, jz, hq⟩ := h r B hr hB
  letI : ∀ j, Ring (T j) := hT
  letI : ∀ j, Module.Free ℤ (T j) := hfree
  letI : ∀ j, Module.Finite ℤ (T j) := hfinite
  obtain ⟨D, _, hd⟩ := uniform_boundedCorners T s hs rings jz
  refine ⟨D ^ (2 * (r * g)), ?_⟩
  intro i c U hU hpos hindex hopen W k hk S hstable
  obtain ⟨j, hj⟩ := hq i c U hU hpos hindex hopen W k hk hstable
  exact hj.toIsogenyData (hd j)

theorem uniform_depth_of_geometric_family
    (ρ : ∀ i, R i →+* Module.End ℤ (H i))
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2 * g) → ℤ))
    (s : Set ι) (hs : s.Finite)
    (rings : ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j))
    (jz : ∀ j ∈ s, JordanZassenhaus.{u} (R j) (Fin (2 * g)))
    (geom : ∀ i, RegularGenerators (fun a : R i => matrixAction (ρ i) (b i) a))
    (τ : ∀ i, (H i ≃ₗ[ℤ] (Fin (2 * g) → ℤ)) →
      Γ i →* Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p])
    (hiso : CornerWitnesses.{u,v,z} ρ τ)
    (e : ∀ i, (H i ≃ₗ[ℤ] (Fin (2 * g) → ℤ)) → ∀ n : ℕ, 0 < n →
      (killedBy (X i) p n →+ (Fin (2 * g) → ZMod (p ^ n))))
    (he : ∀ i c n hn, Function.Injective (e i c n hn))
    (hrep : ∀ i c n hn (z : Γ i) (x y : killedBy (X i) p n),
      z • (x : X i) = (y : X i) →
      ((τ i c z).val.map (PadicInt.toZModPow n)).mulVec (e i c n hn x) = e i c n hn y)
    (h : ℕ) :
    ∃ B : ℕ, ∀ (i : ι) (k : ℕ) (x : X i), (∀ z ∈ Subgroup.derivedSeries (Γ i) h, z • x = x) →
      (p ^ k) • x = 0 → (p ^ B) • x = 0 := by
  exact homology_primary_exponent ρ b s hs rings jz geom τ
    hiso.isogenyBounds e he hrep h

end Q473.DepthBridge
