import Q476.AlgoEquations

/-! A finite-grid identity test over characteristic zero. No polynomial
normalization takes place in the executable part. -/

namespace Q476.Algo
namespace PolyExpr
open MvPolynomial
open scoped NNRat

variable {σ K : Type*} [Field K]

def budget : PolyExpr σ K → ℕ
  | .const _ => 0
  | .var _ => 1
  | .add p q => max p.budget q.budget
  | .mul p q => p.budget + q.budget
  | .pow p n => n * p.budget

theorem degree_budget (p : PolyExpr σ K) : p.toMv.totalDegree ≤ p.budget := by
  induction p with
  | const a => simp [budget, toMv]
  | var i => simp [budget, toMv]
  | add p q hp hq => exact (totalDegree_add _ _).trans (max_le_max hp hq)
  | mul p q hp hq => exact (totalDegree_mul _ _).trans (Nat.add_le_add hp hq)
  | pow p n hp => exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left n hp)

variable {n : ℕ} [DecidableEq K] [CharZero K]

def grid (d : ℕ) : Finset K :=
  (Finset.range (d+1)).image (fun i : ℕ => (i : K))

def identicalZero (p : PolyExpr (Fin n) K) : Bool :=
  let s := Fintype.piFinset (fun _ : Fin n => grid (K := K) p.budget)
  decide (s.filter (fun x => p.value x = 0) = s)

theorem identicalZero_iff (p : PolyExpr (Fin n) K) :
    p.identicalZero = true ↔ p.toMv = 0 := by
  simp only [identicalZero, decide_eq_true_eq, Finset.filter_eq_self]
  constructor
  · intro hz
    by_contra hp
    let S := grid (K := K) p.budget
    have hs : S.card = p.budget + 1 := by
      unfold S grid
      rw [Finset.card_image_of_injective _ (Nat.cast_injective (R := K)), Finset.card_range]
    have h := schwartz_zippel_totalDegree hp S
    have hh : ∀ x ∈ Fintype.piFinset (fun _ : Fin n => S), eval x p.toMv = 0 := by
      intro x hx
      rw [← value_eq_eval]
      exact hz x hx
    rw [Finset.filter_true_of_mem hh, Fintype.card_piFinset] at h
    have hpos : (0 : ℚ≥0) < (S.card : ℚ≥0) := by rw [hs]; positivity
    have ht : (1 : ℚ≥0) ≤ p.toMv.totalDegree / (S.card : ℚ≥0) := by
      simpa [Finset.prod_const, div_self (pow_pos hpos n).ne'] using h
    have ht' := (le_div_iff₀ hpos).mp ht
    rw [one_mul] at ht'
    have hx : S.card ≤ p.toMv.totalDegree := by exact_mod_cast ht'
    have := degree_budget p
    omega
  · intro h x _
    rw [value_eq_eval, h, map_zero]

end PolyExpr
end Q476.Algo

