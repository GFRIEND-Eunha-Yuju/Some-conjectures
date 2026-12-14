import Mathlib
import Q476.GeomBlocks

/-!
# Q476. The trigraded Hilbert function for curves

With at most four free coordinates and three nonempty blocks, at most
one block has two free coordinates. Its residual degree contributes
linearly. We keep both parts of the constant term in the natural numbers.
-/

namespace Q476.GeomLinearCells

open GeomBlocks GeomCells
open scoped Classical

def EventuallyLinear (H : (Fin 3 → ℕ) → ℕ) : Prop :=
  ∃ a b c d : ℝ, ∃ N : ℕ, ∀ n : Fin 3 → ℕ, (∀ i, N ≤ n i) →
    (H n : ℝ) = a * n 0 + b * n 1 + c * n 2 + d

/-- Natural slopes and an integral intercept, represented by a difference. -/
def IntegralFormula (H : (Fin 3 → ℕ) → ℕ) : Prop :=
  ∃ a b c d e N : ℕ, ∀ n : Fin 3 → ℕ, (∀ i, N ≤ n i) →
    H n + d = a * n 0 + b * n 1 + c * n 2 + e

theorem IntegralFormula.toReal {H : (Fin 3 → ℕ) → ℕ} (h : IntegralFormula H) :
    EventuallyLinear H := by
  obtain ⟨a, b, c, d, e, N, hN⟩ := h
  refine ⟨a, b, c, (e : ℝ) - d, N, ?_⟩
  intro n hn
  have eq := congrArg (fun k : ℕ => (k : ℝ)) (hN n hn)
  push_cast at eq
  rw [← add_sub_assoc]
  exact eq_sub_iff_add_eq.mpr eq

theorem IntegralFormula.add {H G : (Fin 3 → ℕ) → ℕ}
    (hH : IntegralFormula H) (hG : IntegralFormula G) :
    IntegralFormula (fun n => H n + G n) := by
  obtain ⟨a, b, c, d, e, N, hN⟩ := hH
  obtain ⟨a', b', c', d', e', M, hM⟩ := hG
  refine ⟨a+a', b+b', c+c', d+d', e+e', max N M, ?_⟩
  intro n hn
  have h₁ := hN n (fun i => (max_le_iff.mp (hn i)).1)
  have h₂ := hM n (fun i => (max_le_iff.mp (hn i)).2)
  simp only [add_mul]
  omega

theorem integral_sum {ι : Type*} (H : ι → (Fin 3 → ℕ) → ℕ)
    (h : ∀ i, IntegralFormula (H i)) (s : Finset ι) :
    IntegralFormula (fun n => ∑ i ∈ s, H i n) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, 0, 0, 0, 0, ?_⟩
    simp
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i).add ih

private theorem counts (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x + y + z ≤ 4) :
    (x = 1 ∧ y = 1 ∧ z = 1) ∨
    (x = 2 ∧ y = 1 ∧ z = 1) ∨
    (x = 1 ∧ y = 2 ∧ z = 1) ∨
    (x = 1 ∧ y = 1 ∧ z = 2) := by
  by_cases h₀ : x = 1
  · by_cases h₁ : y = 1
    · by_cases h₂ : z = 1
      · exact Or.inl ⟨h₀, h₁, h₂⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h₀, h₁, by omega⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h₀, by omega, by omega⟩))
  · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)

private theorem factor_one (n d : ℕ) :
    Nat.choose (n - d + 1 - 1) (1 - 1) = 1 := by
  simp

private theorem factor_two (n d : ℕ) :
    Nat.choose (n - d + 2 - 1) (2 - 1) = n - d + 1 := by
  rw [show (2 - 1 : ℕ) = 1 by decide, Nat.choose_one_right]
  omega

private theorem linear_product (f d : Fin 3 → ℕ)
    (hf : ∀ i, 0 < f i) (hsize : ∑ i, f i ≤ 4) :
    ∃ a b c k : ℕ, ∀ n : Fin 3 → ℕ, (∀ i, d i ≤ n i) →
      (∏ i, Nat.choose (n i - d i + f i - 1) (f i - 1)) + k =
        a * n 0 + b * n 1 + c * n 2 + 1 := by
  rw [Fin.sum_univ_three] at hsize
  rcases counts (f 0) (f 1) (f 2) (hf 0) (hf 1) (hf 2) hsize with
      ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩
  · refine ⟨0, 0, 0, 0, ?_⟩
    intro n _
    rw [Fin.prod_univ_three, h₀, h₁, h₂, factor_one, factor_one, factor_one]
    simp
  · refine ⟨1, 0, 0, d 0, ?_⟩
    intro n hn
    have := hn 0
    rw [Fin.prod_univ_three, h₀, h₁, h₂, factor_two, factor_one, factor_one]
    simp only [one_mul, mul_one, zero_mul]
    omega
  · refine ⟨0, 1, 0, d 1, ?_⟩
    intro n hn
    have := hn 1
    rw [Fin.prod_univ_three, h₀, h₁, h₂, factor_one, factor_two, factor_one]
    simp only [one_mul, mul_one, zero_mul]
    omega
  · refine ⟨0, 0, 1, d 2, ?_⟩
    intro n hn
    have := hn 2
    rw [Fin.prod_univ_three, h₀, h₁, h₂, factor_one, factor_one, factor_two]
    simp only [one_mul, mul_one, zero_mul]
    omega

variable {σ : Type*} [Fintype σ] {M : ℕ}

theorem cell_integral (block : σ → Fin 3) (c : σ → Fin (M+1))
    (bound : (∀ i, 0 < Fintype.card (FreeBlock block c i)) →
      Fintype.card (Free c) ≤ 4) :
    IntegralFormula (fun n => Nat.card (Fiber block c n)) := by
  let N := Finset.univ.sup (degree block (base c)) + 1
  have threshold (n : Fin 3 → ℕ) (hn : ∀ i, N ≤ n i) (i : Fin 3) :
      degree block (base c) i < n i :=
    lt_of_lt_of_le (Nat.lt_succ_of_le
      (Finset.le_sup (f := degree block (base c)) (Finset.mem_univ i))) (hn i)
  by_cases h : ∀ i, 0 < Fintype.card (FreeBlock block c i)
  · have size : (∑ i, Fintype.card (FreeBlock block c i)) ≤ 4 := by
      rw [sum_card_freeBlock]
      exact bound h
    obtain ⟨a, b, d, k, formula⟩ := linear_product
      (fun i => Fintype.card (FreeBlock block c i)) (degree block (base c)) h size
    refine ⟨a, b, d, k, 1, N, ?_⟩
    intro n hn
    have hd := fun i => (threshold n hn i).le
    change Nat.card (Fiber block c n) + k = _
    rw [fiber_card block c n hd h]
    exact formula n hd
  · obtain ⟨i, hi⟩ := not_forall.mp h
    refine ⟨0, 0, 0, 0, 0, N, ?_⟩
    intro n hn
    have : IsEmpty (Fiber block c n) :=
      fiber_empty_of_no_free block c n i (Nat.eq_zero_of_not_pos hi) (threshold n hn i)
    simp

theorem integral_of_standard_cells (block : σ → Fin 3)
    (A : Finset (σ → ℕ)) (M : ℕ) (h : ∀ a ∈ A, ∀ i, a i ≤ M)
    (bound : ∀ c : Cell A M, (∀ i, 0 < Fintype.card (FreeBlock block c.val i)) →
      Fintype.card (Free c.val) ≤ 4) :
    IntegralFormula (fun n =>
      Nat.card {x : σ → ℕ // Standard A x ∧ ∀ i, degree block x i = n i}) := by
  have heq : (fun n : Fin 3 → ℕ =>
      Nat.card {x : σ → ℕ // Standard A x ∧ ∀ i, degree block x i = n i}) =
      (fun n => ∑ c : Cell A M, Nat.card (Fiber block c.val n)) :=
    funext (standard_card block A M h)
  rw [heq]
  exact integral_sum (fun c : Cell A M => fun n => Nat.card (Fiber block c.val n))
    (fun c => cell_integral block c.val (bound c)) Finset.univ

theorem hilbert_of_standard_cells (block : σ → Fin 3)
    (A : Finset (σ → ℕ)) (M : ℕ) (h : ∀ a ∈ A, ∀ i, a i ≤ M)
    (bound : ∀ c : Cell A M, (∀ i, 0 < Fintype.card (FreeBlock block c.val i)) →
      Fintype.card (Free c.val) ≤ 4) :
    EventuallyLinear (fun n =>
      Nat.card {x : σ → ℕ // Standard A x ∧ ∀ i, degree block x i = n i}) :=
  (integral_of_standard_cells block A M h bound).toReal

end Q476.GeomLinearCells
