import Mathlib
import Q473.Rank.Lattice

namespace Q473.Limit

open Q473.Rank

variable {K V F : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Transport the two image inclusions through an identification of the
integral module with the lattice inside the ambient vector space. -/
theorem transport_lattice_image_bounds {ℓ b : ℕ}
    (T : Set V) (S : Set ↥T) (e : M ≃ ↥T)
    (he : ∀ (m : ℕ) (x : M), (e (m • x) : V) = m • (e x : V))
    (Λ : Submodule R M) (hS : ∀ x, x ∈ Λ ↔ e x ∈ S)
    (f : M →ₗ[R] M) (g : ↥T → ↥T) (hg : ∀ x, g (e x) = e (f x))
    (hlo : ∀ x ∈ Λ, (ℓ ^ b) • x ∈ LinearMap.range f)
    (hup : LinearMap.range f ≤ Λ) :
    (∀ x ∈ S, ∃ y, (g y : V) = (ℓ : K) ^ b • (x : V)) ∧
      Set.range g ⊆ S := by
  constructor
  · intro t ht
    obtain ⟨x, rfl⟩ := e.surjective t
    obtain ⟨z, hz⟩ := LinearMap.mem_range.mp (hlo x ((hS x).mpr ht))
    refine ⟨e z, ?_⟩
    rw [hg, hz, he, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  · rintro _ ⟨t, rfl⟩
    obtain ⟨x, rfl⟩ := e.surjective t
    rw [hg]
    exact (hS (f x)).mp (hup (LinearMap.mem_range_self f x))

/-- The single-level bound used for stable thickenings. The only dependence
of the exponent on the isogeny data is through the uniform index bound C. -/
theorem exists_image_bounds_of_isogeny {ℓ n C a : ℕ}
    (T : Set V) (S : Set ↥T) (e : M ≃ ↥T)
    (he : ∀ (m : ℕ) (x : M), (e (m • x) : V) = m • (e x : V))
    (q : M →ₗ[R] N) (q' : N →ₗ[R] M) (α : M →ₗ[R] N) (hℓ : 1 < ℓ)
    (hcancel : Function.Injective (fun x : M => (ℓ ^ n) • x))
    (hleft : ∀ x, q' (q x) = (ℓ ^ n) • x) (hright : ∀ y, q (q' y) = (ℓ ^ n) • y)
    (hcard : Nat.card (N ⧸ LinearMap.range α) = ℓ ^ a) (hbound : ℓ ^ a ≤ C)
    (Λ : Submodule R M)
    (hΛ : Λ = (LinearMap.ker (torsionReduction (ℓ ^ n) q)).comap
      (multipleLattice R M (ℓ ^ n)).mkQ)
    (hS : ∀ x, x ∈ Λ ↔ e x ∈ S) (ev : F → ↥T → ↥T)
    (hev : ∃ u, ∀ x, ev u (e x) = e ((q'.comp α) x)) :
    ∃ u, (∀ x ∈ S, ∃ y, (ev u y : V) = (ℓ : K) ^ Nat.log ℓ C • (x : V)) ∧
      Set.range (ev u) ⊆ S := by
  obtain ⟨u, hu⟩ := hev
  obtain ⟨hlo, hup⟩ := lattice_image_bounds q q' α hℓ hcancel hleft hright hcard hbound Λ hΛ
  exact ⟨u, transport_lattice_image_bounds (K := K) (ℓ := ℓ) (b := Nat.log ℓ C)
    T S e he Λ hS (q'.comp α) (ev u) hu hlo hup⟩

end Q473.Limit
