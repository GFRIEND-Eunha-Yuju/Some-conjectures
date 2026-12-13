import CyclesSuffix
namespace Q404
def SuffixBound (n : ℕ) : Prop :=
  ∀ (h : ℕ), h ≤ n → 2*(h:ℝ) ≤ (2*n:ℕ)/(20*Real.log (2*n:ℕ)) →
  ∀ (d : ℝ), (∀ i, |(∑ j, suffix n h i j)-d| ≤ (2*n:ℕ)/(20*Real.log (2*n:ℕ))) →
  ∀ X Y : Finset (Fin (n-h)), n-h ≤ X.card + Y.card →
    (2*n:ℕ)/(40*Real.log (2*n:ℕ)) * (min X.card Y.card : ℕ) ≤ ∑ i ∈ X, ∑ j ∈ Y, suffix n h i j
end Q404
