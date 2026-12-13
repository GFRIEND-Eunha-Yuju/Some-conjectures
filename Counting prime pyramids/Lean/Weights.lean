import UpperBregman
import Mathlib
open Finset Real
namespace Q404
set_option maxHeartbeats 800000
variable {m r : ℕ}
private theorem best (c w : Fin m → ℝ) (hr : 0 < r) (hm : r ≤ m)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hs : ∑ i, w i = r) :
    ∃ S : Finset (Fin m), S.card = r ∧
    ∑ i, w i * c i ≤ ∑ i, (if i ∈ S then (1:ℝ) else 0) * c i := by
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (n := r) (by simpa)
  obtain ⟨S,hS,hmax⟩ := exists_max_image (univ.powersetCard r)
    (fun A : Finset (Fin m) => ∑ i ∈ A, c i) ⟨T, mem_powersetCard.mpr ⟨hT,ht⟩⟩
  have hc := (mem_powersetCard.mp hS).2
  obtain ⟨a,ha,hmin⟩ := exists_min_image S c (card_pos.mp (hc ▸ hr))
  refine ⟨S,hc,?_⟩
  have hcmp : ∀ i ∉ S, c i ≤ c a := by
    intro i hi
    have hni : i ∉ S.erase a := fun h => hi (mem_of_mem_erase h)
    have h := hmax (insert i (S.erase a)) (mem_powersetCard.mpr
      ⟨subset_univ _, by rw [card_insert_of_notMem hni, card_erase_add_one ha,hc]⟩)

    rw [sum_insert hni] at h
    linarith [add_sum_erase S c ha]
  let u := fun i => if i ∈ S then (1:ℝ) else 0
  have hu : ∑ i, u i = ↑r := by simp [u,hc]
  have h : ∑ i, w i * c i - (∑ i, w i) * c a ≤
      ∑ i, u i * c i - (∑ i, u i) * c a := by
    rw [sum_mul,sum_mul,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [u,ite_eq_left hi]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hw i).2) (sub_nonneg.mpr (hmin i hi))]
    · simp only [u,ite_eq_right hi]
      nlinarith [mul_nonneg (hw i).1 (sub_nonneg.mpr (hcmp i hi))]
  rw [hs,hu] at h
  exact (sub_le_sub_iff_right _).mp h

private theorem improve (W : Matrix (Fin m) (Fin m) ℝ) (i : Fin m)
    (hr : 0 < r) (hm : r ≤ m) (hw : ∀ j, 0 ≤ W i j ∧ W i j ≤ 1)
    (hs : ∑ j, W i j = r) :
    ∃ S : Finset (Fin m), S.card = r ∧
      W.permanent ≤ (W.updateRow i fun j => if j ∈ S then 1 else 0).permanent := by
  let c := fun j => ∑ σ : Equiv.Perm (Fin m), if σ i = j then
    ∏ k ∈ univ.erase i, W k (σ k) else 0
  have he (u : Fin m → ℝ) : (W.updateRow i u).permanent = ∑ j, u j * c j := by
    rw [← Matrix.permanent_transpose,Matrix.permanent]
    simp only [c,mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin m)))]
    refine sum_congr rfl fun σ _ => ?_
    rw [← mul_prod_erase _ _ (mem_univ i)]
    simp only [Matrix.transpose_apply,Matrix.updateRow_self,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
    congr 1
    exact prod_congr rfl fun k hk => by rw [Matrix.updateRow_ne (mem_erase.mp hk).1]
  obtain ⟨S,hS,h⟩ := best c (W i) hr hm hw hs
  refine ⟨S,hS,?_⟩
  rw [he]; rw [← he] at h
  simpa using h


private theorem rounding (W : Matrix (Fin m) (Fin m) ℝ)
    (hr : 0 < r) (hm : r ≤ m) (hw : ∀ i j, 0 ≤ W i j ∧ W i j ≤ 1)
    (hs : ∀ i, ∑ j, W i j = r) (I : Finset (Fin m)) :
    ∃ B : Matrix (Fin m) (Fin m) ℝ, W.permanent ≤ B.permanent ∧
      (∀ i ∉ I, B i = W i) ∧ (∀ i ∈ I, ∃ S : Finset (Fin m), S.card = r ∧
        ∀ j, B i j = if j ∈ S then 1 else 0) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨W,le_rfl,by simp,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨B,hB,ho,hI⟩ := ih
    obtain ⟨S,hS,h⟩ := improve B i hr hm (by rw [ho i hi]; exact hw i)
      (by rw [ho i hi]; exact hs i)
    refine ⟨_,hB.trans h,?_,?_⟩
    · intro k hk
      simp only [mem_insert,not_or] at hk
      rw [Matrix.updateRow_ne hk.1, ho k hk.2]
    · intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · exact ⟨S,hS,by simp⟩
      · rw [Matrix.updateRow_ne (show k ≠ i by rintro rfl; contradiction)]
        exact hI k hk

private theorem rounded_le (W : Matrix (Fin m) (Fin m) ℝ)
    (hr : 0 < r) (hm : r ≤ m) (hw : ∀ i j, 0 ≤ W i j ∧ W i j ≤ 1)
    (hs : ∀ i, ∑ j, W i j = r) :
    W.permanent ≤ ((r.factorial : ℝ) ^ ((1:ℝ) / r)) ^ m := by
  obtain ⟨B,hB,_,hI⟩ := rounding W hr hm hw hs univ
  choose S hS h using fun i => hI i (mem_univ i)
  let M : Matrix (Fin m) (Fin m) ℕ := Matrix.of fun i j => if j ∈ S i then 1 else 0
  have hM : ∀ i j, M i j ≤ 1 := by intro i j; simp [M]; split <;> simp
  have hsum : ∀ i, ∑ j, M i j = r := by intro i; simp [M,hS]
  have hp : B.permanent = (M.permanent : ℝ) := by
    simp [Matrix.permanent,h,M]
  refine hB.trans ?_
  rw [hp]
  simpa only [hsum,prod_const,card_univ,Fintype.card_fin] using Bregman.permanent_le m M hM

private theorem factorial_log (r : ℕ) (hr : 0 < r) :
    log r.factorial ≤ (r : ℝ) * log r - r + 1 + log r := by
  induction r,hr using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h : (0:ℝ) < n := by exact_mod_cast hn
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
    rw [Real.log_div h.ne' (by positivity)] at h1
    have h2 := (le_div_iff₀ (show 0 < (n:ℝ)+1 by positivity)).mp (le_sub_iff_add_le.mp h1)
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),Nat.cast_succ]
    nlinarith



theorem weighted_permanent_le (W : Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m → ℝ) (hr : 0 < r) (hm : r ≤ m) (hs : ∀ i, 0 < s i)
    (hW : ∀ i j, 0 ≤ W i j) (hrow : ∀ i, ∑ j, W i j = s i)
    (hcap : ∀ i j, W i j * r ≤ s i) :
    W.permanent ≤ (∏ i, s i) * Real.exp (-(m : ℝ) + m * (1 + Real.log r) / r) := by
  have h : (0:ℝ) < r := by exact_mod_cast hr
  let V : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => W i j * r / s i
  have hV : ∀ i j, 0 ≤ V i j ∧ V i j ≤ 1 := by
    intro i j
    exact ⟨div_nonneg (mul_nonneg (hW i j) h.le) (hs i).le,(div_le_one (hs i)).mpr (hcap i j)⟩
  have hsum : ∀ i, ∑ j, V i j = r := by
    intro i
    simp only [V,Matrix.of_apply,← sum_div,← sum_mul,hrow]
    field_simp [(hs i).ne']
  have he : W.permanent = (∏ i, s i / (r:ℝ)) * V.permanent := by
    rw [← Matrix.permanent_transpose W,← Matrix.permanent_transpose V,Matrix.permanent,
      Matrix.permanent,mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [Matrix.transpose_apply,V,Matrix.of_apply]
    field_simp [(hs i).ne']
  have hb := rounded_le V hr hm hV hsum
  rw [he]
  refine (mul_le_mul_of_nonneg_left hb (prod_nonneg fun i _ => div_nonneg (hs i).le h.le)).trans ?_
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,div_mul_eq_mul_div,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => (hs i).le)
  rw [Real.rpow_def_of_pos (by positivity),← Real.exp_nat_mul]
  conv_lhs => rhs; rw [← Real.exp_log h,← Real.exp_nat_mul]
  rw [← Real.exp_sub,Real.exp_le_exp]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (factorial_log r hr) (Nat.cast_nonneg (α := ℝ) m)]

end Q404
