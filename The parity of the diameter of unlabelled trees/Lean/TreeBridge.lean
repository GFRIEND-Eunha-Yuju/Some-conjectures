import TreeBase
import TreeInsert
open PowerSeries Finset
namespace Walsh
noncomputable section
private def brA (h : ℕ) : PowerSeries ℝ := PowerSeries.mk fun n => rLe n h
private def brD (h : ℕ) : PowerSeries ℝ := PowerSeries.mk fun n => rHeight n h
private def brP (h : ℕ) : PowerSeries ℝ := PowerSeries.mk fun n => bHeight n h
private def brG : ℕ → PowerSeries ℝ
  | 0 => 0
  | h+1 => PowerSeries.mk fun n => ∑ d ∈ n.divisors, (d:ℝ) * rLe d h
private def brQ (h : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => ∑ d ∈ n.divisors, (d:ℝ) * rHeight d h

private theorem brProd (A D : PowerSeries ℝ) (n : ℕ) :
    coeff n (A * D) = ∑ k ∈ range (n+1), coeff k A * coeff (n-k) D := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j D)]

private theorem brStep (h : ℕ) : brG h + brQ h = brG (h+1) := by
  ext n
  cases h with
  | zero => simp [brG, brQ, rHeight]
  | succ h =>
    simp only [brG, brQ, map_add, coeff_mk, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [rHeight]
    ring

private theorem brDiff (h n : ℕ) :
    coeff n (brA (h+1) - brA h) = rHeight n (h+1) := by
  simp [brA, rHeight]

private theorem brCentral (h n : ℕ) :
    coeff n (brA (h+1) - brA h - brA h * brD h) = cHeight n (h+1) := by
  rw [map_sub, brDiff, brProd, cHeight]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [brA, brD, sum_rHeight, mul_comm]

private theorem brRec (h n : ℕ) :
    (n:ℝ) * coeff n (brA h) = coeff n (brA h) + coeff n (brA h * brG h) := by
  cases h with
  | zero =>
    by_cases e : n = 1
    · simp [e, brG]
    simp [brG, brA, rLe_base, e]
  | succ h =>
    cases n with
    | zero => simp [brA, brG, rLe_zero]
    | succ n =>
      rw [mul_comm (brA _), brProd, sum_range_succ', sum_range_succ]
      simp only [brG, brA, coeff_mk, Nat.add_sub_add_right, Nat.sub_self,
        Nat.sub_zero, rLe_zero, Nat.divisors_zero, Finset.sum_empty,
        mul_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [rLe_rec n h, add_comm]
      congr 1
      apply sum_congr rfl
      intro k _
      rw [mul_comm]

theorem treeBridge (n h : ℕ) (hd : ∀ d, rHeight d h = 0 ∨ 1 ≤ rHeight d h) :
    (∑ k ∈ range (n+1), rLe k h * rHeight (n-k) h) ≤ rHeight n (h+1) ∧
    rHeight n (h+1) ≤ (∑ k ∈ range (n+1), rLe k (h+1) * rHeight (n-k) h) ∧
    (∑ k ∈ range (n+1), rLe k h * bHeight (n-k) h) ≤ cHeight n (h+1) ∧
    cHeight n (h+1) ≤ (∑ k ∈ range (n+1), rLe k (h+1) * bHeight (n-k) h) := by
  have aux := treeInsertion (brA h) (brA (h+1)) (brD h) (brP h) (brG h) (brQ h)
    (fun k => by simpa [brA] using rLe_nonneg k h)
    (fun k => by simpa [brA] using rLe_nonneg k (h+1))
    (fun k => by simpa [brD] using hd k)
    (by
      intro k
      cases h with
      | zero => simp [brG]
      | succ h =>
        simp only [brG, coeff_mk]
        exact sum_nonneg fun d _ => mul_nonneg (Nat.cast_nonneg _) (rLe_nonneg d h))
    (by intro k; simp [brQ, brD])
    (by intro k; rw [brProd]; simp [brP, brD, bHeight])
    (brRec h)
    (by rw [brStep]; exact brRec (h+1))
    (by simp [brA, rLe_zero])
    (by simp [brA, rLe_one])
    (by simp [brA, rLe_zero])
    (by simp [brA, rLe_one])
    (by simp [brD, rHeight_eq_zero 0 h (Nat.zero_le h)])
    (by cases h <;> simp [brG]) n
  rw [brCentral, brDiff] at aux
  simpa only [brProd, brA, brD, brP, coeff_mk] using aux

end
end Walsh


