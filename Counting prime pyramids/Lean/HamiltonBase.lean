import Mathlib

namespace Q404

open scoped Classical

def Robust {α : Type} [Fintype α] (E : α → α → Prop) (ν τ : ℝ) : Prop :=
  ∀ X : Finset α, τ * Fintype.card α ≤ X.card →
    (X.card : ℝ) ≤ (1 - τ) * Fintype.card α →
    (X.card : ℝ) + ν * Fintype.card α ≤
      (Finset.univ.filter fun j =>
        ν * Fintype.card α ≤ ((X.filter fun i => E i j).card : ℝ)).card

def MinDegree {α : Type} [Fintype α] (E : α → α → Prop) (γ : ℝ) : Prop :=
  ∀ i, γ * Fintype.card α ≤ ((Finset.univ.filter (E i)).card : ℝ)

end Q404
