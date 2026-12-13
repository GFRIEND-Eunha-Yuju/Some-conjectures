import Mathlib
open Finset
namespace Smith
private theorem rot {A : Type} [AddCommMonoid A] (g : ℕ → A) (K x : ℕ) (hk : 0 < K) :
    ∑ i ∈ range K, g ((x+i)%K) = ∑ i ∈ range K, g i := by
  apply sum_nbij' (fun i => (x+i)%K) (fun i => (K-x%K+i)%K)
  · intro i hi; exact mem_range.mpr (Nat.mod_lt _ hk)
  · intro i hi; exact mem_range.mpr (Nat.mod_lt _ hk)
  · intro i hi
    have h := Nat.mod_lt x hk
    change (K-x%K+(x+i)%K)%K=i
    rw [Nat.add_mod_mod, ← Nat.add_assoc ]

    have he : K-x%K+x+i = K*(x/K+1)+i := by
      have ht := Nat.mod_add_div x K
      rw [Nat.mul_add,Nat.mul_one]
      omega
    rw [he, Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp hi)]
  · intro i hi
    have h := Nat.mod_lt x hk
    change (x+(K-x%K+i)%K)%K=i
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod x K, ← Nat.add_assoc,
      Nat.add_sub_of_le h.le, Nat.add_mod_left, Nat.mod_eq_of_lt (mem_range.mp hi)]
  · intros; rfl

private theorem cell (B R x y : ℕ) (hb : 0 < B) (hr : 0 < R)
    (h : (x/R+y/R)%B ≠ B-1) :
    (x+y)/ (B*R) = (x/R+y/R)/B := by
  rw [mul_comm B R, ← Nat.div_div_eq_div_mul]
  have hx := Nat.mod_add_div x R
  have hy := Nat.mod_add_div y R
  have hx' := Nat.mod_lt x hr
  have hy' := Nat.mod_lt y hr
  have hh : (x+y)/R = x/R + y/R ∨ (x+y)/R = x/R + y/R + 1 := by
    have lo : x/R+y/R ≤ (x+y)/R := (Nat.le_div_iff_mul_le hr).mpr (by nlinarith [Nat.zero_le (x%R), Nat.zero_le (y%R)])
    have hi : (x+y)/R < x/R+y/R+2 := (Nat.div_lt_iff_lt_mul hr).mpr (by nlinarith)
    omega
  rcases hh with hh|hh
  · rw [hh]
  rw [hh]
  have h' := Nat.mod_lt (x/R+y/R) hb
  have he := Nat.mod_add_div (x/R+y/R) B
  apply Nat.div_eq_of_lt_le <;> nlinarith [show (x/R+y/R)%B+1 < B by omega, Nat.zero_le ((x/R+y/R)%B)]

private theorem chunk {A : Type} [AddCommMonoid A] (g : ℕ → A) (K L B x : ℕ)
    (hk : K=L*B) (hK : 0<K) (hb : 0<B) :
    ∑ i ∈ range K, g ((x+i)%K) = ∑ a ∈ range L, ∑ b ∈ range B, g (a*B+b) := by
  rw [rot g K x hK, hk]
  clear hk hK
  induction L with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,sum_range_succ,ih]

private theorem hist_bound (J K : ℕ) (hJ : 0<J) (hK : 0<K) (q : ℕ → ℕ) (hq : ∀ j<J, q j<K)
    (F G : ℕ → ℂ) (E : ℕ → ℝ) (hG : ∀ i, ‖G i‖ ≤ 1) (hE : ∀ i, |E i| ≤ 2)
    (h : ∀ j<J, ‖F j-G (q j)‖ ≤ E (q j)) :
    ‖(J:ℂ)⁻¹ * (∑ j ∈ range J, F j) - (K:ℂ)⁻¹ * (∑ k ∈ range K, G k)‖ ≤
    (∑ k ∈ range K, E k)/(K:ℝ)+4*∑ k ∈ range K, |((∑ j ∈ range J, if q j=k then (1:ℝ) else 0)/J)-1/(K:ℝ)| := by
  let p (k : ℕ) : ℝ := (∑ j ∈ range J, if q j=k then (1:ℝ) else 0)/J
  have real_sum : ∑ k ∈ range K, p k * E k = (∑ j ∈ range J, E (q j))/(J:ℝ) := by
    simp only [p, div_mul_eq_mul_div, sum_mul, ← sum_div]
    rw [sum_comm]
    simp [ite_mul, hq, mem_range]
    apply congrArg (· / (J:ℝ))
    exact sum_congr rfl fun j hj => by simp [hq j (mem_range.mp hj)]
  have complex_sum : ∑ k ∈ range K, (p k : ℂ) * G k = (J:ℂ)⁻¹ * ∑ j ∈ range J, G (q j) := by
    simp only [p, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum, div_mul_eq_mul_div,
      sum_mul, ← sum_div, ← div_eq_inv_mul]
    rw [sum_comm]
    apply congrArg (· / (J:ℂ))
    exact sum_congr rfl fun j hj => by simp [apply_ite Complex.ofReal, ite_mul, hq j (mem_range.mp hj)]
  let d k := |p k - 1/(K:ℝ)|
  have h1 : ‖(J:ℂ)⁻¹ * (∑ j ∈ range J, F j) - (J:ℂ)⁻¹ * (∑ j ∈ range J, G (q j))‖ ≤
      ∑ k ∈ range K, p k * E k := by
    rw [real_sum, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum fun j hj => h j (mem_range.mp hj))) (by positivity)
  have h2 : ‖(J:ℂ)⁻¹ * (∑ j ∈ range J, G (q j)) - (K:ℂ)⁻¹ * (∑ k ∈ range K, G k)‖ ≤
      ∑ k ∈ range K, d k := by
    rw [← complex_sum, mul_sum, ← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro k _
    rw [← sub_mul, norm_mul]
    have he : ‖(p k:ℂ)-(K:ℂ)⁻¹‖ = d k := by
      simpa [d] using Complex.norm_real (p k - 1/(K:ℝ))
    rw [he]
    exact mul_le_of_le_one_right (abs_nonneg _) (hG k)
  have h3 : ∑ k ∈ range K, p k * E k ≤ (∑ k ∈ range K, E k)/(K:ℝ) + 3 * ∑ k ∈ range K, d k := by
    rw [sum_div, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro k _
    have hh := le_abs_self ((p k - 1/(K:ℝ))*E k)
    rw [abs_mul] at hh
    have hn := abs_nonneg (p k - 1/(K:ℝ))
    dsimp [d]
    have eq : 1/(K:ℝ)*E k = E k/K := by ring
    rw [sub_mul,eq] at hh
    linarith [mul_le_mul_of_nonneg_left (hE k) hn]
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((J:ℂ)⁻¹ * (∑ j ∈ range J, G (q j))) _).trans
  change _ ≤ _ + 4*∑ k ∈ range K, d k
  linarith
theorem lin_hist (J K L B U V R x : ℕ) (hK : K = L*B) (hU : U = K*R) (hV : V = B*R)
    (hJ : 0<J) (hL : 0<L) (hB : 0<B) (hR : 0<R) (y : ℕ → ℕ) (hy : ∀ j < J, y j < U)
    (f : ℕ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖(J:ℂ)⁻¹ * (∑ j ∈ range J, f (((x + y j)%U)/V)) - (L:ℂ)⁻¹ * (∑ i ∈ range L, f i)‖ ≤
    4/(B:ℝ)+4*∑ k ∈ range K, |((∑ j ∈ range J, if y j/R=k then (1:ℝ) else 0)/J)-1/(K:ℝ)| := by
  let q j := y j / R
  let G i := f (((x/R+i)%K)/B)
  let E (i : ℕ) : ℝ := if ((x/R+i)%K)%B = B-1 then 2 else 0
  let F j := f (((x+y j)%U)/V)
  have hk : 0<K := hK.symm ▸ Nat.mul_pos hL hB
  have hq : ∀ j<J, q j<K := fun j hj => (Nat.div_lt_iff_lt_mul hR).mpr (hU ▸ hy j hj)
  have hm (a : ℕ) : (a % K) % B = a % B := Nat.mod_mod_of_dvd a (hK.symm ▸ dvd_mul_left B L)
  have h : ∀ j<J, ‖F j-G (q j)‖ ≤ E (q j) := by
    intro j hj
    unfold E
    split_ifs with h
    · exact (norm_sub_le _ _).trans (by unfold F G; linarith [hf (((x+y j)%U)/V), hf (((x/R+q j)%K)/B)])
    rw [hm] at h
    have hc := cell B R x (y j) hB hR h
    have hz : U = L*V := by rw [hU,hK,hV,mul_assoc]
    dsimp [F,G,q]
    rw [hz,Nat.mod_mul_left_div_self,hK,Nat.mod_mul_left_div_self,hV,hc,sub_self,norm_zero]
  have g : ∑ k ∈ range K, G k = (B:ℂ)*∑ i ∈ range L, f i := by
    unfold G
    rw [chunk (fun t => f (t/B)) K L B (x/R) hK hk hB, mul_sum]
    apply sum_congr rfl
    intro a _
    have he (b : ℕ) (hb : b ∈ range B) : f ((a*B+b)/B) = f a := by
      rw [add_comm,Nat.add_mul_div_right _ _ hB,Nat.div_eq_of_lt (mem_range.mp hb),zero_add]
    rw [sum_congr rfl he]
    simp
  have e : ∑ k ∈ range K, E k = (L:ℝ)*2 := by
    unfold E
    rw [chunk (fun t => if t%B=B-1 then (2:ℝ) else 0) K L B (x/R) hK hk hB]
    have ee (a : ℕ) : (∑ b ∈ range B, if (a*B+b)%B=B-1 then (2:ℝ) else 0) = 2 := by
      have ep (b : ℕ) (h : b ∈ range B) : (if (a*B+b)%B=B-1 then (2:ℝ) else 0) = if b=B-1 then 2 else 0 := by
        rw [mul_comm a B,Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp h)]
      rw [sum_congr rfl ep]
      simp [show B-1<B by omega]
    simp only [ee, sum_const, card_range, nsmul_eq_mul]
  have he : ∀ i, |E i| ≤ 2 := by intro i; unfold E; split <;> norm_num
  have t := hist_bound J K hJ hk q hq F G E (fun i => hf _) he h
  have hu : (K:ℂ)⁻¹ * ((B:ℂ)*∑ i ∈ range L, f i) = (L:ℂ)⁻¹ * ∑ i ∈ range L, f i := by
    rw [hK,Nat.cast_mul]
    have hb : (B:ℂ) ≠ 0 := by exact_mod_cast hB.ne'
    have hl : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
  rw [g,e,hu] at t
  have hh : (L:ℝ)*2/K ≤ 4/(B:ℝ) := by
    rw [hK,Nat.cast_mul]
    field_simp
    linarith
  exact t.trans (by gcongr)
end Smith
