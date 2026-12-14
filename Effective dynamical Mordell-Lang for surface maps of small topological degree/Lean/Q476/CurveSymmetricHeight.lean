import Mathlib

/-! An explicit comparison for Sym² of two projective lines.
The two local maxima agree at nonarchimedean places. At each archimedean
place the ratio lies between one half and two. -/

namespace Q476.CurveSymmetricHeight

open Height Height.AdmissibleAbsValues

variable {F : Type*} [Field F]

/-- On the Segre quadric, at least one of the two middle coordinates
is bounded by the maximum of the two outer ones. -/
private theorem local_bounds (v : AbsoluteValue F ℝ) (a b c d : F)
    (det : b * c = a * d) (k : ℝ) (hk : 1 ≤ k)
    (triangle : ∀ x y : F, ∀ t : ℝ, v x ≤ t → v y ≤ t → v (x + y) ≤ k * t) :
    ((⨆ i, v (![a, b + c, d] i)) ≤ k * (⨆ i, v (![a, b, c, d] i))) ∧
    ((⨆ i, v (![a, b, c, d] i)) ≤ k * (⨆ i, v (![a, b + c, d] i))) := by
  let S := ⨆ i, v (![a, b + c, d] i)
  let T := ⨆ i, v (![a, b, c, d] i)
  have three (i : Fin 3) : v (![a, b + c, d] i) ≤ S := Finite.le_ciSup_of_le i le_rfl
  have four (i : Fin 4) : v (![a, b, c, d] i) ≤ T := Finite.le_ciSup_of_le i le_rfl
  have ha : v a ≤ S := three 0
  have hd : v d ≤ S := three 2
  have hsum : v (b + c) ≤ S := three 1
  have hS : 0 ≤ S := (v.nonneg a).trans ha
  have hT : 0 ≤ T := (v.nonneg a).trans (four 0)
  have scaleS := le_mul_of_one_le_left hS hk
  have scaleT := le_mul_of_one_le_left hT hk
  have small : v b ≤ S ∨ v c ≤ S := by
    by_contra! big
    have upper : v b * v c ≤ S * S := by
      rw [← map_mul, det, map_mul]
      exact mul_le_mul ha hd (v.nonneg d) hS
    apply upper.not_gt
    calc
      S * S ≤ S * v c := mul_le_mul_of_nonneg_left big.2.le hS
      _ < v b * v c := mul_lt_mul_of_pos_right big.1 (hS.trans_lt big.2)
  have other (x y : F) (hx : v x ≤ S) (hxy : v (x + y) ≤ S) : v y ≤ k * S := by
    have h := triangle (x + y) (-x) S hxy (by rw [v.map_neg]; exact hx)
    rwa [← sub_eq_add_neg, add_sub_cancel_left] at h
  have middle : v b ≤ k * S ∧ v c ≤ k * S := by
    rcases small with hb | hc
    · exact ⟨hb.trans scaleS, other b c hb hsum⟩
    · exact ⟨other c b hc (by rw [add_comm]; exact hsum), hc.trans scaleS⟩
  constructor
  · apply ciSup_le
    intro i
    fin_cases i
    · exact (four 0).trans scaleT
    · exact triangle b c T (four 1) (four 2)
    · exact (four 3).trans scaleT
  · apply ciSup_le
    intro i
    fin_cases i
    · exact ha.trans scaleS
    · exact middle.1
    · exact middle.2
    · exact hd.trans scaleS

variable [AdmissibleAbsValues F]

open Multiset in
private theorem logHeight_sub_le {ι κ : Type*} [Finite ι] [Finite κ]
    {x : ι → F} {y : κ → F} (hx : x ≠ 0) (hy : y ≠ 0)
    (arch : ∀ v : AbsoluteValue F ℝ, (⨆ i, v (x i)) ≤ 2 * (⨆ i, v (y i)))
    (finite : ∀ v : AbsoluteValue F ℝ, IsNonarchimedean v →
      (⨆ i, v (x i)) = ⨆ i, v (y i)) :
    logHeight x - logHeight y ≤ (totalWeight F : ℝ) * Real.log 2 := by
  have same : (∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (x i)) =
      ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (y i) := by
    apply congrArg finprod
    funext v
    exact finite v.val (isNonarchimedean _ v.prop)
  have bound : mulHeight x ≤ 2 ^ totalWeight F * mulHeight y := by
    rw [mulHeight_eq hx, mulHeight_eq hy, same, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (finprod_nonneg fun v =>
      Real.iSup_nonneg_of_nonnegHomClass v.val _)
    rw [← prod_replicate, totalWeight, ← map_const', ← prod_map_mul]
    exact prod_map_le_prod_map₀ _ _
      (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) fun v _ => arch v
  apply sub_le_iff_le_add.mpr
  have compare := Real.log_le_log (mulHeight_pos x) bound
  rw [Real.log_mul (by positivity : (2 : ℝ) ^ totalWeight F ≠ 0) (mulHeight_ne_zero y),
    Real.log_pow] at compare
  exact compare

/-- A nonzero symmetric square and its four Segre coordinates differ in
logarithmic height by at most one log 2 per archimedean multiplicity. -/
theorem segre_bound (a b c d : F) (det : b * c = a * d)
    (hn : ![a, b + c, d] ≠ 0) :
    |logHeight ![a, b + c, d] - logHeight ![a, b, c, d]| ≤
      (totalWeight F : ℝ) * Real.log 2 := by
  have hn' : ![a, b, c, d] ≠ 0 := by
    intro h
    have ha : a = 0 := congrFun h 0
    have hb : b = 0 := congrFun h 1
    have hc : c = 0 := congrFun h 2
    have hd : d = 0 := congrFun h 3
    apply hn
    ext i
    fin_cases i <;> simp [ha, hb, hc, hd]
  have arch (v : AbsoluteValue F ℝ) :=
    local_bounds v a b c d det 2 (by norm_num) fun x y t hx hy =>
      (v.add_le x y).trans (by rw [two_mul]; exact add_le_add hx hy)
  have finite (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) :
      (⨆ i, v (![a, b + c, d] i)) = ⨆ i, v (![a, b, c, d] i) := by
    have h := local_bounds v a b c d det 1 le_rfl fun x y t hx hy =>
      (hv x y).trans (by rw [one_mul]; exact sup_le hx hy)
    rw [one_mul, one_mul] at h
    exact le_antisymm h.1 h.2
  exact abs_sub_le_iff.mpr
    ⟨logHeight_sub_le hn hn' (fun v => (arch v).1) finite,
     logHeight_sub_le hn' hn (fun v => (arch v).2) (fun v hv => (finite v hv).symm)⟩

theorem projective_bound {a b c d : F} (hab : ![a, b] ≠ 0) (hcd : ![c, d] ≠ 0)
    (hn : ![a * c, a * d + b * c, b * d] ≠ 0) :
    |logHeight ![a * c, a * d + b * c, b * d] -
      (logHeight ![a, b] + logHeight ![c, d])| ≤ (totalWeight F : ℝ) * Real.log 2 := by
  have product : logHeight ![a * c, a * d, b * c, b * d] =
      logHeight ![a, b] + logHeight ![c, d] := by
    simp only [logHeight_eq_log_mulHeight]
    rw [← mulHeight_mul_mulHeight hab hcd, Real.log_mul (mulHeight_ne_zero _) (mulHeight_ne_zero _)]
  rw [← product]
  exact segre_bound _ _ _ _ (by ring) hn

theorem affine_bound (x y : F) :
    |logHeight ![x * y, x + y, 1] - (logHeight₁ x + logHeight₁ y)| ≤
      (totalWeight F : ℝ) * Real.log 2 := by
  have hx : ![x, 1] ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  have hy : ![y, 1] ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  have hn : ![x * y, x * 1 + 1 * y, (1 : F) * 1] ≠ 0 := by
    intro h
    have : (1 : F) * 1 = 0 := congrFun h 2
    exact one_ne_zero ((one_mul _).symm.trans this)
  simpa only [logHeight₁_eq_logHeight, one_mul, mul_one] using projective_bound hx hy hn

open WeierstrassCurve.Affine in
theorem sym2_bound (W : WeierstrassCurve.Affine F) (P Q : W.Point) :
    |logHeight (P.sym2x Q) - (P.naiveHeight + Q.naiveHeight)| ≤
      (totalWeight F : ℝ) * Real.log 2 := by
  have pair (x : Fin 2 → F) : ![x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  have nonzero (R : W.Point) : ![R.xRep 0, R.xRep 1] ≠ 0 := by
    rw [pair]
    exact R.xRep_ne_zero
  have h := projective_bound (nonzero P) (nonzero Q) (P.sym2x_ne_zero Q)
  rw [pair, pair] at h
  exact h

end Q476.CurveSymmetricHeight
