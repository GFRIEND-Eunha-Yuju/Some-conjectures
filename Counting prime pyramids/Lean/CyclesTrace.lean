import Mathlib

namespace Q404

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def walkWt (R : ι → ι → ℝ) (k : ℕ) (x : Fin (k+1) → ι) : ℝ :=
  (∏ t : Fin k, R (x t.castSucc) (x t.succ)) * R (x (Fin.last k)) (x 0)

/-- Summing over the final vertex removes one transition. -/
theorem openWalk_sum (R : ι → ι → ℝ) (hs : ∀ i, ∑ j, R i j = 1) (k : ℕ) :
    (∑ x : Fin (k+1) → ι, ∏ t : Fin k, R (x t.castSucc) (x t.succ)) =
      (Fintype.card ι : ℝ) := by
  induction k with
  | zero => simp [Fintype.card_fun]
  | succ k ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (k+2) => ι)).sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Eq.trans ?_ ih
    refine Finset.sum_congr rfl fun x _ => ?_
    calc
      _ = ∑ y : ι, (∏ t : Fin k, R (x t.castSucc) (x t.succ)) * R (x (Fin.last k)) y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_
          rw [show i.castSucc.succ = i.succ.castSucc from rfl]
          simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc]
        · rw [show (Fin.last k).succ = Fin.last (k+1) from rfl]
          simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last]
      _ = _ := by rw [← Finset.mul_sum, hs, mul_one]

theorem walkWt_sum_le (R : ι → ι → ℝ) (hR : ∀ i j, 0 ≤ R i j)
    (hs : ∀ i, ∑ j, R i j = 1) {b : ℝ} (hmax : ∀ i j, R i j ≤ b) (k : ℕ) :
    ∑ x, walkWt R k x ≤ (Fintype.card ι : ℝ) * b := by
  rw [← openWalk_sum R hs k, Finset.sum_mul]
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (hmax _ _) (Finset.prod_nonneg fun _ _ => hR _ _)

end Q404
