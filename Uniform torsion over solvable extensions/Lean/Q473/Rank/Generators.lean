import Mathlib
import Q473.Rank.Models

/-! Reducing additive integral representations and their blocks to a fixed matrix family. -/

namespace Q473.Rank

variable {R I : Type*} {σ N : Type} [AddCommGroup R] [Fintype σ]

/-- The same integral coefficients work after every change of coefficient ring. -/
theorem linComb_of_integral_coefficients (k : Type) [CommRing k]
    (ρ : R →+ Matrix N N ℤ) (gen : σ → R) (r : R)
    (z : σ → ℤ) (hz : ∑ s, z s • gen s = r) (a b : N) :
    (ρ r a b : k) = linComb (fun s => ρ (gen s)) (fun s => (z s : k)) a b := by
  let entry : R →+ k :=
    { toFun := fun u => (ρ u a b : k)
      map_zero' := by simp
      map_add' := by intros; simp }
  change entry r = ∑ s, (z s : k) * entry (gen s)
  rw [← hz]
  simp only [map_sum, map_zsmul, zsmul_eq_mul]

/-- An integral generating family gives a spanning family for each reduced matrix. -/
theorem representation_linComb (k : Type) [CommRing k]
    (ρ : R →+ Matrix N N ℤ) (gen : σ → R)
    (hgen : ∀ r, ∃ z : σ → ℤ, ∑ s, z s • gen s = r) (r : R) :
    ∃ x : σ → k, (ρ r).map (fun n => (n : k)) = linComb (fun s => ρ (gen s)) x := by
  obtain ⟨z, hz⟩ := hgen r
  refine ⟨fun s => (z s : k), ?_⟩
  apply Matrix.ext
  exact linComb_of_integral_coefficients k ρ gen r z hz

/-- Each block uses the same generating matrices, with its own coefficients. -/
theorem blocks_linComb (k : Type) [CommRing k]
    (ρ : R →+ Matrix N N ℤ) (gen : σ → R)
    (hgen : ∀ r, ∃ z : σ → ℤ, ∑ s, z s • gen s = r) (blocks : I → I → R) :
    ∀ i j, ∃ x : σ → k, ∀ a b,
      (ρ (blocks i j) a b : k) = linComb (fun s => ρ (gen s)) x a b := by
  intro i j
  obtain ⟨z, hz⟩ := hgen (blocks i j)
  exact ⟨fun s => (z s : k), linComb_of_integral_coefficients k ρ gen (blocks i j) z hz⟩

/-- The entrywise form used by the line obstruction for a specified block action. -/
theorem blocks_linComb_of_eq (k : Type) [CommRing k]
    (ρ : R →+ Matrix N N ℤ) (gen : σ → R)
    (hgen : ∀ r, ∃ z : σ → ℤ, ∑ s, z s • gen s = r) (blocks : I → I → R)
    (f : I → I → N → N → k) (hf : ∀ i j a b, f i j a b = (ρ (blocks i j) a b : k)) :
    ∀ i j, ∃ x : σ → k, ∀ a b, f i j a b = linComb (fun s => ρ (gen s)) x a b := by
  intro i j
  obtain ⟨x, hx⟩ := blocks_linComb k ρ gen hgen blocks i j
  exact ⟨x, fun a b => (hf i j a b).trans (hx a b)⟩

end Q473.Rank
