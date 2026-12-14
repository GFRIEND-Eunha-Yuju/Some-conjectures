import Q475.Variety

noncomputable section
namespace Q475

structure ExpBlock (n : ℕ) where
  support : Finset (Fin n → ℤ)
  coeff : (Fin n → ℤ) → MvPolynomial (Fin n) ℂ

variable {n r : ℕ}

def ExpBlock.term (b : ExpBlock n) (p : Point n) (u : Fin n → ℤ) : ℂ :=
  MvPolynomial.eval p.1 (b.coeff u) * character u p.2

def ExpBlock.total (b : ExpBlock n) (p : Point n) : ℂ :=
  ∑ u ∈ b.support, b.term p u

def ExpBlock.Minimal (b : ExpBlock n) (p : Point n) : Prop :=
  b.support.Nonempty ∧ (∀ u ∈ b.support, b.term p u ≠ 0) ∧
    (∑ u ∈ b.support, b.term p u) = 0 ∧
    ∀ R : Finset (Fin n → ℤ), R ⊂ b.support → R.Nonempty →
      (∑ u ∈ R, b.term p u) ≠ 0

def ExpBlock.MinimalOn (b : ExpBlock n) (V : Set (Point n)) : Prop :=
  b.support.Nonempty ∧ (∀ u ∈ b.support, (fun p : V => b.term p.val u) ≠ 0) ∧
    (∀ p : V, (∑ u ∈ b.support, b.term p.val u) = 0) ∧
    ∀ R : Finset (Fin n → ℤ), R ⊂ b.support → R.Nonempty →
      (fun p : V => ∑ u ∈ R, b.term p.val u) ≠ 0

def ExpClosed (V : Set (Point n)) : Prop :=
  ∃ E : Finset (ExpBlock n), ∀ p : Point n, (∀ i, p.2 i ≠ 0) →
    (p ∈ V ↔ ∀ b ∈ E, b.total p = 0)

def pureStabilizer (V : Set (Point n)) : Set (Fin n → ℂ) :=
  {z | (∀ i, z i ≠ 0) ∧ ∀ p : Point n, p ∈ V ↔ (p.1, z * p.2) ∈ V}

def blockDifferences (B : Finset (ExpBlock n)) : Set (Fin n → ℚ) :=
  {v | ∃ b ∈ B, ∃ u ∈ b.support, ∃ w ∈ b.support, v = fun i => ((u i - w i : ℤ) : ℚ)}

def rationalPoint (β : Fin r → ℂ) (Q : Fin n → Fin r → ℚ) : Fin n → ℂ :=
  fun i => ∑ j, Q i j • β j

end Q475

