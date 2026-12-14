import Mathlib
import Q476.GeomRankLimit
import Q476.GeomCellPolynomial
import Q476.GeomBlocks

/-!
# A Hilbert polynomial from the partition of standard exponents

On a surface at most five variables can remain free in a cell with
three grading blocks. Once all three degrees are large, cells which omit
one of the blocks are empty, and the others contribute a polynomial of
total degree at most two.
-/

namespace Q476.GeomHilbertCells

open GeomRankLimit GeomBlocks GeomCells
open scoped Classical

/-- All three degrees must exceed the common threshold. -/
def EventuallyQuadratic (H : (Fin 3 → ℕ) → ℕ) : Prop :=
  ∃ Q : ℝ → ℝ → ℝ → ℝ, IsQuadraticForm3 Q ∧
    ∃ a b c d : ℝ, ∃ N : ℕ, ∀ n : Fin 3 → ℕ, (∀ i, N ≤ n i) →
      (H n : ℝ) = Q (n 0) (n 1) (n 2) + a * n 0 + b * n 1 + c * n 2 + d

theorem zero_form : IsQuadraticForm3 (fun _ _ _ => 0) := by
  refine ⟨0, 0, 0, 0, 0, 0, ?_⟩
  intro x y z
  ring

theorem eventually_zero {H : (Fin 3 → ℕ) → ℕ} (N : ℕ)
    (hz : ∀ n : Fin 3 → ℕ, (∀ i, N ≤ n i) → H n = 0) : EventuallyQuadratic H := by
  refine ⟨_, zero_form, 0, 0, 0, 0, N, ?_⟩
  intro n hn
  simp [hz n hn]

theorem EventuallyQuadratic.add {H G : (Fin 3 → ℕ) → ℕ}
    (hH : EventuallyQuadratic H) (hG : EventuallyQuadratic G) :
    EventuallyQuadratic (fun n => H n + G n) := by
  obtain ⟨Q, hQ, a, b, c, d, N, hN⟩ := hH
  obtain ⟨R, hR, a', b', c', d', M, hM⟩ := hG
  refine ⟨fun x y z => Q x y z + R x y z, ?_, a+a', b+b', c+c', d+d', max N M, ?_⟩
  · obtain ⟨xx, yy, zz, xy, xz, yz, hq⟩ := hQ
    obtain ⟨xx', yy', zz', xy', xz', yz', hr⟩ := hR
    refine ⟨xx+xx', yy+yy', zz+zz', xy+xy', xz+xz', yz+yz', ?_⟩
    intro x y z
    change Q x y z + R x y z = _
    rw [hq, hr]
    ring
  · intro n hn
    rw [Nat.cast_add, hN n (fun i => (max_le_iff.mp (hn i)).1),
      hM n (fun i => (max_le_iff.mp (hn i)).2)]
    ring

theorem eventually_sum {ι : Type*} (H : ι → (Fin 3 → ℕ) → ℕ)
    (h : ∀ i, EventuallyQuadratic (H i)) (s : Finset ι) :
    EventuallyQuadratic (fun n => ∑ i ∈ s, H i n) := by
  induction s using Finset.induction_on with
  | empty =>
    apply eventually_zero 0
    simp
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i).add ih

variable {σ : Type*} [Fintype σ] {M : ℕ}

/-- A single truncated cell. Only cells meeting each grading block
require a bound on the total number of free coordinates. -/
theorem cell_hilbert (block : σ → Fin 3) (c : σ → Fin (M+1))
    (bound : (∀ i, 0 < Fintype.card (FreeBlock block c i)) →
       Fintype.card (Free c) ≤ 5) :
    EventuallyQuadratic (fun n => Nat.card (Fiber block c n)) := by
  let N := Finset.univ.sup (degree block (base c)) + 1
  have threshold (n : Fin 3 → ℕ) (hn : ∀ i, N ≤ n i) (i : Fin 3) :
      degree block (base c) i < n i :=
    lt_of_lt_of_le (Nat.lt_succ_of_le
      (Finset.le_sup (f := degree block (base c)) (Finset.mem_univ i))) (hn i)
  by_cases h : ∀ i, 0 < Fintype.card (FreeBlock block c i)
  · have size : (∑ i, Fintype.card (FreeBlock block c i)) ≤ 5 := by
      rw [sum_card_freeBlock]
      exact bound h
    obtain ⟨Q, hQ, u, v, w, d, formula⟩ :=
      GeomCellPolynomial.cell_polynomial (fun i => Fintype.card (FreeBlock block c i))
        (degree block (base c)) h size
    refine ⟨Q, hQ, u, v, w, d, N, ?_⟩
    intro n hn
    have hn' := fun i => (threshold n hn i).le
    change (Nat.card (Fiber block c n) : ℝ) = _
    rw [fiber_card block c n hn' h]
    exact formula n hn'
  · obtain ⟨i, hi⟩ := not_forall.mp h
    apply eventually_zero N
    intro n hn
    haveI : IsEmpty (Fiber block c n) :=
      fiber_empty_of_no_free block c n i (Nat.eq_zero_of_not_pos hi) (threshold n hn i)
    letI := Fintype.ofFinite (Fiber block c n)
    change Nat.card (Fiber block c n) = 0
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_zero_iff.mpr inferInstance

/-- A finite list of forbidden exponents and the transcendence bound give
the trigraded Hilbert polynomial. -/
theorem hilbert_of_standard_cells (block : σ → Fin 3)
    (A : Finset (σ → ℕ)) (M : ℕ) (h : ∀ a ∈ A, ∀ i, a i ≤ M)
    (bound : ∀ c : Cell A M, (∀ i, 0 < Fintype.card (FreeBlock block c.val i)) →
      Fintype.card (Free c.val) ≤ 5) :
    EventuallyQuadratic (fun n =>
      Nat.card {x : σ → ℕ // Standard A x ∧ ∀ i, degree block x i = n i}) := by
  have heq : (fun n : Fin 3 → ℕ =>
      Nat.card {x : σ → ℕ // Standard A x ∧ ∀ i, degree block x i = n i}) =
      (fun n => ∑ c : Cell A M, Nat.card (Fiber block c.val n)) :=
    funext (standard_card block A M h)
  rw [heq]
  exact eventually_sum (fun c : Cell A M => fun n => Nat.card (Fiber block c.val n))
    (fun c => cell_hilbert block c.val (bound c)) Finset.univ

end Q476.GeomHilbertCells
