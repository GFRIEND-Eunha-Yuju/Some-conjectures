import Q472.Lattice.Remainders
import Q472.Lattice.SmallHeight
import Q472.Lattice.CommonMultiple

/-!
For a finitely generated subgroup, bounded height of reduced representatives
and finiteness of height balls yield a common multiplier for its saturation.
The multiplier is existential. Its value is not needed for a rank argument.
-/

namespace Q472.Lattice.Northcott

variable {G : Type*} [AddCommGroup G]

theorem boundedDivision (h : G → ℝ) (hzero : h 0 = 0)
    (hnonneg : ∀ x, 0 ≤ h x) (hadd : ∀ x y, h (x + y) ≤ h x + h y)
    (hscale : ∀ (n : ℕ) (x : G), h (n • x) = (n : ℝ) * h x)
    (hfinite : ∀ C : ℝ, {x : G | h x ≤ C}.Finite) :
    ∀ (r : ℕ) (g : (Fin r → ℤ) →+ G),
      ∃ e : ℕ, 0 < e ∧ ∀ x : G, (∃ n : ℕ, 0 < n ∧ ∃ z, n • x = g z) →
        ∃ y, e • x = g y := by
  intro r g
  obtain ⟨C, hC⟩ := SmallHeight.bound g h hzero hnonneg hadd hscale
  obtain ⟨e, he, huniform⟩ :=
    CommonMultiple.uniform g {x : G | h x ≤ C} (hfinite C)
  refine ⟨e, he, ?_⟩
  rintro x ⟨n, hn, z, hx⟩
  obtain ⟨q, b, hb, hred⟩ := Remainders.reduce g x n hn z hx
  obtain ⟨y, hy⟩ := huniform (x - g q) (hC n hn b hb (x - g q) hred)
    ⟨n, hn, b, hred⟩
  refine ⟨y + e • q, ?_⟩
  rw [map_add, map_nsmul, ← hy, ← smul_add, sub_add_cancel]

end Q472.Lattice.Northcott
