import Mathlib

/-!
# Exponents of a monomial in one block

The multiplicities in a multiset give the exponent vector.  The version
using multichoose also covers the empty block, which contributes only in
degree zero.
-/

namespace Q476.GeomStars

variable (σ : Type*) [Fintype σ] (n : ℕ)

theorem stars_finite : Finite {x : σ → ℕ // ∑ i, x i = n} := by
  classical
  exact Finite.of_equiv (Sym σ n) (Sym.equivNatSumOfFintype σ n)

theorem stars_multichoose :
    Nat.card {x : σ → ℕ // ∑ i, x i = n} = Nat.multichoose (Fintype.card σ) n := by
  classical
  rw [Nat.card_congr (Sym.equivNatSumOfFintype σ n).symm, Nat.card_eq_fintype_card]
  exact Sym.card_sym_eq_multichoose σ n

theorem stars_card (hσ : 0 < Fintype.card σ) :
    Nat.card {x : σ → ℕ // ∑ i, x i = n} =
      Nat.choose (n + Fintype.card σ - 1) (Fintype.card σ - 1) := by
  rw [stars_multichoose, Nat.multichoose_eq, Nat.add_comm (Fintype.card σ) n]
  exact Nat.choose_symm_of_eq_add (by omega)

theorem stars_card_zero (hσ : Fintype.card σ = 0) :
    Nat.card {x : σ → ℕ // ∑ i, x i = n} = if n = 0 then 1 else 0 := by
  rw [stars_multichoose, hσ]
  cases n <;> simp [Nat.multichoose_zero_succ]

theorem stars_card_one (hσ : Fintype.card σ = 1) :
    Nat.card {x : σ → ℕ // ∑ i, x i = n} = 1 := by
  rw [stars_multichoose, hσ, Nat.multichoose_one]

theorem stars_card_two (hσ : Fintype.card σ = 2) :
    Nat.card {x : σ → ℕ // ∑ i, x i = n} = n + 1 := by
  rw [stars_multichoose, hσ, Nat.multichoose_two]

theorem stars_card_three (hσ : Fintype.card σ = 3) :
    Nat.card {x : σ → ℕ // ∑ i, x i = n} = (n + 1) * (n + 2) / 2 := by
  rw [stars_card σ n (by omega), hσ]
  change (n + 2).choose 2 = _
  rw [Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega, Nat.mul_comm]

theorem stars_ncard (hσ : 0 < Fintype.card σ) :
    {x : σ → ℕ | ∑ i, x i = n}.ncard =
      Nat.choose (n + Fintype.card σ - 1) (Fintype.card σ - 1) :=
  stars_card σ n hσ

theorem stars_ncard_one (hσ : Fintype.card σ = 1) :
    {x : σ → ℕ | ∑ i, x i = n}.ncard = 1 :=
  stars_card_one σ n hσ

theorem stars_ncard_two (hσ : Fintype.card σ = 2) :
    {x : σ → ℕ | ∑ i, x i = n}.ncard = n + 1 :=
  stars_card_two σ n hσ

theorem stars_ncard_three (hσ : Fintype.card σ = 3) :
    {x : σ → ℕ | ∑ i, x i = n}.ncard = (n + 1) * (n + 2) / 2 :=
  stars_card_three σ n hσ

end Q476.GeomStars
