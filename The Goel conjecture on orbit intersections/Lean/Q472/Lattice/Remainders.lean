import Mathlib

/-! Reduction to bounded coefficients in the Northcott argument.
The homomorphism need not be injective, and its target may have torsion. -/

namespace Q472.Lattice.Remainders

variable {G : Type*} [AddCommGroup G] {r : ℕ}

theorem reduce (g : (Fin r → ℤ) →+ G) (x : G) (n : ℕ) (hn : 0 < n)
    (z : Fin r → ℤ) (hx : n • x = g z) :
    ∃ q b : Fin r → ℤ, (∀ i, 0 ≤ b i ∧ b i < (n : ℤ)) ∧ n • (x - g q) = g b := by
  refine ⟨fun i => z i / (n : ℤ), fun i => z i % (n : ℤ), ?_, ?_⟩
  · intro i
    have hpos : 0 < (n : ℤ) := by exact_mod_cast hn
    exact ⟨Int.emod_nonneg (z i) (ne_of_gt hpos), Int.emod_lt_of_pos (z i) hpos⟩
  · rw [smul_sub, hx, ← map_nsmul, ← map_sub]
    apply congrArg g
    funext i
    change z i - n • (z i / (n : ℤ)) = z i % (n : ℤ)
    rw [nsmul_eq_mul, Int.emod_def]

end Q472.Lattice.Remainders
