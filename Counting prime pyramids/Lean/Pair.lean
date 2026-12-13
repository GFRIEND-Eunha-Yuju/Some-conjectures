import Mathlib

open Finset
namespace Q404

/-- Direct second-moment count. Cauchy–Schwarz on the product space
avoids removing either heavy marginal separately. -/
theorem pair_bound {α : Type*} [Fintype α] (w : α → ℝ)
    (good : α → α → Prop) [DecidableRel good] (B L : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hB : ∑ i, w i ^ 2 ≤ B)
    (hL : L ≤ ∑ i, w i) (hpos : 0 ≤ L)
    (hgood : ∀ i, 3 * (∑ j, w j) ≤ 4 * ∑ j ∈ univ.filter (good i), w j) :
    9 * L ^ 4 ≤ 16 * ((univ.filter (fun p : α × α =>
      good p.1 p.2 ∧ 0 < w p.1 ∧ 0 < w p.2)).card : ℝ) * B ^ 2 := by
  let G := univ.filter (fun p : α × α => good p.1 p.2 ∧ 0 < w p.1 ∧ 0 < w p.2)
  let W : α × α → ℝ := fun p => w p.1 * w p.2
  have hmass : (∑ p ∈ G, W p) = ∑ i, w i * ∑ j ∈ univ.filter (good i), w j := by
    unfold G
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp [W]
    by_cases hi : 0 < w i
    · by_cases hj : 0 < w j
      · simp [hi, hj, mul_ite]
      · simp [le_antisymm (le_of_not_gt hj) (hw j)]
    · simp [le_antisymm (le_of_not_gt hi) (hw i)]
  have hlow : 3 * L ^ 2 ≤ 4 * ∑ p ∈ G, W p := by
    rw [hmass]
    calc
      _ ≤ 3 * (∑ i, w i) ^ 2 := by gcongr
      _ = ∑ i, w i * (3 * ∑ j, w j) := by rw [← sum_mul]; ring
      _ ≤ ∑ i, w i * (4 * ∑ j ∈ univ.filter (good i), w j) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hgood i) (hw i)
      _ = _ := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have hsq : (∑ p ∈ G, (W p)^2) ≤ B^2 := by
    calc
      _ ≤ ∑ p, (W p)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = (∑ i, w i ^ 2)^2 := by
        rw [Fintype.sum_prod_type, sq, sum_mul]
        simp only [W, mul_pow, mul_sum]
      _ ≤ B^2 := by gcongr
  have hcs : (∑ p ∈ G, W p)^2 ≤ (G.card : ℝ) * ∑ p ∈ G, (W p)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq G (fun _ => (1 : ℝ)) W
  calc
    _ = (3 * L ^ 2)^2 := by ring
    _ ≤ (4 * ∑ p ∈ G, W p)^2 := by gcongr
    _ = 16 * (∑ p ∈ G, W p)^2 := by ring
    _ ≤ 16 * ((G.card : ℝ) * B^2) := by
      exact mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hsq (by positivity))) (by norm_num)
    _ = _ := by rw [mul_assoc]

end Q404

namespace Q404
set_option maxHeartbeats 1200000 in
/-- The two marginal distributions both come from the same permanent.
Only pairs supported by positive matrix entries contribute. -/
theorem matrix_pair_bound {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (good : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) [DecidableRel good]
    (B : ℝ) (hp : ∀ i j, 0 ≤ P i j)
    (hB : (P.map fun x => x^2).permanent ≤ B)
    (hL : Real.exp (-(n:ℝ)) ≤ P.permanent)
    (hgood : ∀ σ, 3 * P.permanent ≤ 4 * ∑ τ ∈ univ.filter (good σ), ∏ i, P (τ i) i) :
    9 * Real.exp (-(n:ℝ)) ^ 4 ≤ 16 * ((univ.filter (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      good p.1 p.2 ∧ 0 < (∏ i, P (p.1 i) i) ∧ 0 < (∏ i, P (p.2 i) i))).card : ℝ) * B ^ 2 := by
  have hB' : (∑ σ : Equiv.Perm (Fin n), (∏ i, P (σ i) i)^2) ≤ B := by
    simpa only [Matrix.permanent, Matrix.map_apply, prod_pow] using hB
  unfold Matrix.permanent at hL hgood
  exact pair_bound (fun σ => ∏ i, P (σ i) i) good B (Real.exp (-(n:ℝ)))
    (fun σ => prod_nonneg fun i _ => hp _ _) hB' hL (Real.exp_pos _).le hgood

end Q404
