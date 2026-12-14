import Mathlib
import Q473.ModelBridge.Assembly
import Q473.DepthBridge.Primary
import Q473.DepthBridge.OpenModels
import Q473.DepthBridge.Transport
import Q473.DepthBridge.Identity

/-! From a finite list of endomorphism orders to one exponent on the entire
family. All choices of coordinates are made before imposing a depth bound. -/

namespace Q473.DepthBridge

open Q473.Limit Q473.Rank Q473.ModelBridge

universe u v w

variable {p g : ℕ} [Fact p.Prime] {ι : Type u}
    {R H : ι → Type} [∀ i, Ring (R i)] [∀ i, AddCommGroup (H i)]
    [∀ i, Module.Free ℤ (R i)] [∀ i, Module.Finite ℤ (R i)]
    {Γ : ι → Type v} [∀ i, Group (Γ i)]
    {X : ι → Type w} [∀ i, AddCommGroup (X i)] [∀ i, SMul (Γ i) (X i)]

/-- Uniform quotient data only for open subgroups of bounded index,
on positive powers of the family and at positive levels. -/
def HomologyIsogenyBounds (ρ : ∀ i, R i →+* Module.End ℤ (H i))
    (τ : ∀ i, (H i ≃ₗ[ℤ] (Fin (2 * g) → ℤ)) →
      Γ i →* Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p]) : Prop :=
  ∀ r B : ℕ, 0 < r → 0 < B →
    letI := padicBlockAction p (Fin (2 * g))
      (Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p]) r
    ∃ C : ℕ, ∀ (i : ι) (c : H i ≃ₗ[ℤ] (Fin (2 * g) → ℤ))
      (U : Subgroup (Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p])),
      U ≤ (τ i c).range →
      0 < U.relIndex (τ i c).range → U.relIndex (τ i c).range ≤ B →
      IsOpen ((U.comap (τ i c).range.subtype : Subgroup (τ i c).range) :
        Set (τ i c).range) →
      ∀ (W : Submodule ℚ_[p] (Fin r × Fin (2 * g) → ℚ_[p])) (k : ℕ), 0 < k →
      let S := thickening (padicLattice p (Fin r × Fin (2 * g))) W (p : ℚ_[p]) k
      (∀ z ∈ U, Set.MapsTo (z • ·) S S) →
      HasIsogenyData (fun s => matrixAction (ρ i) c (Module.finBasis ℤ (R i) s)) S k C

theorem homology_primary_exponent
    (ρ : ∀ i, R i →+* Module.End ℤ (H i))
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2 * g) → ℤ))
    (s : Set ι) (hs : s.Finite)
    (rings : ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j))
    (jz : ∀ j ∈ s, JordanZassenhaus.{u} (R j) (Fin (2 * g)))
    (geom : ∀ i, RegularGenerators (fun a : R i => matrixAction (ρ i) (b i) a))
    (τ : ∀ i, (H i ≃ₗ[ℤ] (Fin (2 * g) → ℤ)) →
      Γ i →* Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p])
    (hiso : HomologyIsogenyBounds ρ τ)
    (e : ∀ i, (H i ≃ₗ[ℤ] (Fin (2 * g) → ℤ)) → ∀ n : ℕ, 0 < n →
      (killedBy (X i) p n →+ (Fin (2 * g) → ZMod (p ^ n))))
    (he : ∀ i c n hn, Function.Injective (e i c n hn))
    (hrep : ∀ i c n hn (z : Γ i) (x y : killedBy (X i) p n),
      z • (x : X i) = (y : X i) →
      ((τ i c z).val.map (PadicInt.toZModPow n)).mulVec (e i c n hn x) = e i c n hn y)
    (h : ℕ) :
    ∃ B : ℕ, ∀ (i : ι) (k : ℕ) (x : X i), (∀ z ∈ Subgroup.derivedSeries (Γ i) h, z • x = x) →
      (p ^ k) • x = 0 → (p ^ B) • x = 0 := by
  classical
  obtain ⟨T, hT, j, hrepModel, hsplit⟩ := finite_split_models ρ b s hs rings jz geom
  letI : Fintype T := hT
  have hex : ∀ i, ∃ (t : T) (c : H i ≃ₗ[ℤ] (Fin (2 * g) → ℤ)),
      ∀ a : R i, ∃ z : Fin (Module.finrank ℤ (R (j t))) → ℤ_[p],
        ∀ u v, (matrixAction (ρ i) c a u v : ℤ_[p]) =
          linComb (basisMatrices ρ b (j t)) z u v := by
    intro i
    obtain ⟨t, c, _, _, hz⟩ := hrepModel i
    refine ⟨t, c, fun a => ?_⟩
    obtain ⟨z, _, heq⟩ := hz a
    exact ⟨fun m => (z m : ℤ_[p]), heq ℤ_[p]⟩
  choose tag c hc using hex
  let family (t : T) : Set (Subgroup (Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p])) :=
    {L | ∃ i, tag i = t ∧ (τ i (c i)).range = L}
  have bounds (t : T) : IsogenyBounds (basisMatrices ρ b (j t)) (family t) := by
    refine isogenyBounds_of_open _ _ (fun r _ => basis_block_identity (p := p)
      (ρ (j t)) (b (j t)) r) ?_
    intro r B hr hB
    obtain ⟨C, hC⟩ := hiso r B hr hB
    refine ⟨C, ?_⟩
    intro L hL
    obtain ⟨i, htag, heq⟩ := hL
    subst L
    subst t
    intro U hU hpos hindex hopen W k hk S hstable
    exact transport_isogenyData
      (fun a => matrixAction (ρ i) (c i) (Module.finBasis ℤ (R i) a))
      (basisMatrices ρ b (j (tag i)))
      (fun a => hc i (Module.finBasis ℤ (R i) a))
      (hC i (c i) U hU hpos hindex hopen W k hk hstable)
  obtain ⟨B, hbound⟩ := uniform_primary_exponent.{v,w}
    (fun t => basisMatrices ρ b (j t)) hsplit family bounds h
  refine ⟨B, fun i => ?_⟩
  exact hbound (Γ i) (X i) (τ i (c i))
    ⟨tag i, i, rfl, rfl⟩ (e i (c i)) (he i (c i)) (hrep i (c i))

end Q473.DepthBridge
