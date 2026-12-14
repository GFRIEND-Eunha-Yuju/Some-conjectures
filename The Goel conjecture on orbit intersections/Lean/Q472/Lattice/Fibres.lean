import Q472.Presentation.Presentation

/-!
The two fibre tests for the multiplicative group of a field. Candidate lists
need only contain all actual roots. Both tests check the power equation.
-/

namespace Q472.Lattice.Fibres

variable {K : Type*} [Field K] [DecidableEq K]

private theorem power_iff (n : ℕ) (b z : Additive Kˣ) :
    (n : ℤ) • b = z ↔ b.toMul ^ n = z.toMul := by
  rw [natCast_zsmul]
  rfl

def tests (roots : ℕ → Kˣ → List Kˣ)
    (covers : ∀ n : ℕ, 2 ≤ n → ∀ x y : Kˣ, y ^ n = x → y ∈ roots n x) :
    Q472.Presentation.FibreTests (Additive Kˣ) where
  noTorsion n := (roots n 1).all (fun y => decide (y ^ n = 1 → y = 1))
  divisible n z := (roots n z.toMul).any (fun y => decide (y ^ n = z.toMul))
  free_spec := by
    intro n hn
    simp only [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro hall b hb
      have hy : b.toMul ^ n = 1 := (power_iff n b 0).mp hb
      exact hall b.toMul (covers n hn 1 b.toMul hy) hy
    · intro h y _ hy
      exact h (Additive.ofMul y) ((power_iff n (Additive.ofMul y) 0).mpr hy)
  div_spec := by
    intro n hn z
    simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨y, _, hy⟩
      exact ⟨Additive.ofMul y, (power_iff n (Additive.ofMul y) z).mpr hy⟩
    · rintro ⟨b, hb⟩
      have hy := (power_iff n b z).mp hb
      exact ⟨b.toMul, covers n hn z.toMul b.toMul hy, hy⟩

end Q472.Lattice.Fibres
