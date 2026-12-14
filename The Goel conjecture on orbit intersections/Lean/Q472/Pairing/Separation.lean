import Q472.Height.Threshold
import Q472.Pairing.Matching

/-!
Section 3. The height estimate for a minimal block gives a logarithmic
bound for the index of each side repeated in that block. Either repetition
puts the solution in the same explicit finite square.
-/

namespace Q472.Pairing.Separation

variable {I J W : Type*} [AddCommGroup W]

/-- The two estimates required of the encoded, signed terms at indices n, m. -/
def RepeatedBounds (f : I ⊕ J → W) (n m D : ℕ) : Prop :=
  ∀ b : Finset (I ⊕ J), b.Nonempty → (∑ z ∈ b, f z) = 0 →
    (∀ t : Finset (I ⊕ J), t ⊆ b → t.Nonempty → (∑ z ∈ t, f z) = 0 → t = b) →
    (∀ i k : I, Sum.inl i ∈ b → Sum.inl k ∈ b → i ≠ k →
      (n : ℝ) ≤ (D : ℝ) * (1 + Real.log (((max n m : ℕ) : ℝ) + 2))) ∧
    (∀ j k : J, Sum.inr j ∈ b → Sum.inr k ∈ b → j ≠ k →
      (m : ℝ) ≤ (D : ℝ) * (1 + Real.log (((max n m : ℕ) : ℝ) + 2)))

/-- Above the finite square each minimal zero block has at most one
summand of each sign. -/
theorem separated_of_gt {f : I ⊕ J → W} {n m C D : ℕ}
    (hC : 0 < C) (hm : m ≤ C * (n + 1)) (hn : n ≤ C * (m + 1))
    (hrep : RepeatedBounds f n m D)
    (hgt : Height.Threshold.bound C D < max n m) :
    Matching.SeparatedBlocks f := by
  intro b hne hz hmin
  obtain ⟨left, right⟩ := hrep b hne hz hmin
  constructor
  · intro i k hi hk
    by_contra h
    exact (not_le_of_gt hgt) (Height.Threshold.box (D := D) hC hm (left i k hi hk h))
  · intro j k hj hk
    by_contra h
    have boundRight := right j k hj hk h
    rw [max_comm n m] at boundRight hgt
    exact (not_le_of_gt hgt) (Height.Threshold.box (D := D) hC hn boundRight)

end Q472.Pairing.Separation
