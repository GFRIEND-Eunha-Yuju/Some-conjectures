import ExDefs
open Polynomial MeasureTheory
namespace Q411

theorem sob_pos {g h : ℝ} (hg : 0 ≤ g) (hh : 0 < h) {p : ℝ[X]} (hp : p ≠ 0) :
    0 < sob g h p p := by
  obtain ⟨x,hx,hpx⟩ := (Set.Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)).exists_notMem_finset p.roots.toFinset
  have hx0 : p.eval x ≠ 0 := fun e => hpx (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr e))
  have hi : 0 < ∫ x in (-1 : ℝ)..1, p.eval x * p.eval x := by
    have hc : Continuous (fun y : ℝ => p.eval y * p.eval y) := p.continuous.mul p.continuous
    refine (intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun t => mul_self_nonneg (p.eval t))
      (hc.intervalIntegrable (-1) 1)).mpr ⟨by norm_num, ?_⟩
    exact lt_of_lt_of_le (((hc.isOpen_support).inter isOpen_Ioo).measure_pos volume
      ⟨x, mul_ne_zero hx0 hx0, hx⟩) (measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self))
  unfold sob
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (half_pos hi)
      (mul_nonneg hg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))))
    (mul_nonneg hh.le (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))

theorem Orth.unique {g h : ℝ} {n : ℕ} {p q : ℝ[X]} (hp : Orth g h n p)
    (hq : Orth g h n q) (hg : 0 ≤ g) (hh : 0 < h) (_hn : 0 < n) : p = q := by
  by_contra hpq
  have hne := sub_ne_zero.mpr hpq
  have hd : (p-q).natDegree < n := by
    have hu : (p-q).natDegree ≤ n := natDegree_sub_le _ _ |>.trans (by simp [hp.2.1,hq.2.1])
    refine lt_of_le_of_ne hu ?_
    intro he
    apply leadingCoeff_ne_zero.mpr hne
    rw [leadingCoeff, he, coeff_sub, ← hp.2.1, hp.1.coeff_natDegree, hp.2.1, ← hq.2.1, hq.1.coeff_natDegree, sub_self]
  have ha : sob g h (p-q) (p-q) = sob g h p (p-q) - sob g h q (p-q) := by
    have hh (r : ℝ[X]) : sob g h (p-q) r = sob g h p r - sob g h q r := by
      have it (s : ℝ[X]) : IntervalIntegrable (fun x => s.eval x * r.eval x) volume (-1 : ℝ) 1 :=
        (s.continuous.mul r.continuous).intervalIntegrable _ _
      unfold sob
      simp only [map_sub, eval_sub, sub_mul]
      rw [intervalIntegral.integral_sub (it p) (it q)]
      ring
    exact hh (p-q)
  rw [hp.2.2 _ hd, hq.2.2 _ hd, sub_self] at ha
  exact (sob_pos hg hh hne).ne' ha

end Q411

