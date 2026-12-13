import Mathlib
open Finset ComplexConjugate
namespace Smith
namespace Auto
noncomputable def ft (Q : ℕ) (f : ℕ → ℂ) (z : ℂ) := ∑ x ∈ range Q, f x * z^x

lemma shift (Q x : ℕ) (hx : x < Q) (f : ℕ → ℂ) :
    ∑ y ∈ range Q, f ((x+y)%Q) = ∑ y ∈ range Q, f y := by
  apply sum_bij' (fun y _ => (x+y)%Q) (fun t _ => (Q-x+t)%Q)
  · intros; exact mem_range.mpr (Nat.mod_lt _ (by omega))
  · intros; exact mem_range.mpr (Nat.mod_lt _ (by omega))
  · intro y hy
    rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.sub_add_cancel hx.le, Nat.add_mod_left,
      Nat.mod_eq_of_lt (mem_range.mp hy)]
  · intro t ht
    rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_sub_of_le hx.le, Nat.add_mod_left,
      Nat.mod_eq_of_lt (mem_range.mp ht)]
  · intros; rfl

lemma cnj (z : ℂ) (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

lemma orth (Q : ℕ) (z : ℂ) (hz : IsPrimitiveRoot z Q) (hn : ‖z‖ = 1)
    (x y : ℕ) (hx : x < Q) (hy : y < Q) :
    ∑ j ∈ range Q, (z^j)^x * conj ((z^j)^y) = if x = y then (Q:ℂ) else 0 := by
  split
  · subst y
    have H (j : ℕ) : (z^j)^x * conj ((z^j)^x) = 1 := cnj _ (by simp [norm_pow,hn])
    simp only [H]; simp
  · rename_i h
    have hne : z^x * conj (z^y) ≠ 1 := by
      intro he
      apply h
      apply hz.pow_inj hx hy
      calc
        z^x = z^x * (conj (z^y) * z^y) := by rw [mul_comm (conj _), cnj _ (by simp [norm_pow,hn]), mul_one]
        _ = z^y := by rw [← mul_assoc, he, one_mul]
    have hp : (z^x * conj (z^y))^Q = 1 := by
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, Nat.mul_comm x Q, Nat.mul_comm y Q,
        pow_mul, pow_mul, hz.pow_eq_one]; simp
    calc
      _ = ∑ j ∈ range Q, (z^x * conj (z^y))^j := by
        apply sum_congr rfl
        intro j _
        rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm x j, Nat.mul_comm y j]
      _ = 0 := by rw [geom_sum_eq hne, hp, sub_self, zero_div]

lemma parseval (Q : ℕ) (z : ℂ) (hz : IsPrimitiveRoot z Q) (hn : ‖z‖ = 1)
    (f : ℕ → ℂ) : ∑ j ∈ range Q, ‖ft Q f (z^j)‖^2 = Q * ∑ x ∈ range Q, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  have conv (u : ℂ) : ((‖u‖^2 : ℝ) : ℂ) = u * conj u := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_mul, Complex.ofReal_natCast]
  simp only [Complex.ofReal_sum, conv, ft, map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm]
  calc
    _ = ∑ y ∈ range Q, (f y * conj (f x)) * (∑ j ∈ range Q, (z^j)^y * conj ((z^j)^x)) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [sum_eq_single_of_mem x hx]
      · rw [orth Q z hz hn x x (mem_range.mp hx) (mem_range.mp hx), if_pos rfl]
        ring
      · intro y hy hne
        rw [orth Q z hz hn y x (mem_range.mp hy) (mem_range.mp hx), if_neg hne, mul_zero]

noncomputable def corr (Q : ℕ) (f : ℕ → ℂ) (w : ℂ) (y : ℕ) :=
  ∑ x ∈ range Q, f x * conj (f ((x+y)%Q)) * w^x

lemma corr_ft (Q : ℕ) (f : ℕ → ℂ) (w z : ℂ) (hz : z^Q = 1) (hn : ‖z‖ = 1) :
    ft Q (corr Q f w) z = ft Q (fun x => f x * w^x) (conj z) * conj (ft Q f (conj z)) := by
  have h (x y : ℕ) : (conj z)^x * z^((x+y)%Q) = z^y := by
    have ha : z^((x+y)%Q) = z^(x+y) := by
      calc
        _ = z^((x+y)%Q + Q*((x+y)/Q)) := by rw [pow_add, pow_mul z Q, hz, one_pow, mul_one]
        _ = _ := by rw [Nat.mod_add_div]
    rw [ha, pow_add, ← mul_assoc, ← mul_pow, mul_comm (conj z), cnj _ hn, one_pow, one_mul]
  simp only [ft, corr, sum_mul, map_sum, map_mul, map_pow, starRingEnd_self_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [← shift Q x (mem_range.mp hx) (fun t => conj (f t) * z^t), mul_sum]
  apply sum_congr rfl
  intro y _
  linear_combination -f x * w^x * conj (f ((x+y)%Q)) * h x y

end Auto
open Auto
theorem joint_auto (Q : ℕ) (hQ : 0 < Q) (f : ℕ → ℂ) (hf : ∀ x < Q, ‖f x‖ ≤ 1)
    (ε : ℝ) (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖((Q:ℂ)⁻¹ * ∑ x ∈ Finset.range Q, f x * z^x)‖ ≤ ε)
    (w : ℂ) (hw : ‖w‖ = 1) :
    (Q:ℝ)⁻¹ * (∑ y ∈ Finset.range Q, ‖((Q:ℂ)⁻¹ * ∑ x ∈ Finset.range Q,
      f x * conj (f ((x+y)%Q)) * w^x)‖^2) ≤ ε^2 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / Q)
  have hz : IsPrimitiveRoot z Q := Complex.isPrimitiveRoot_exp Q hQ.ne'
  have hn : ‖z‖ = 1 := hz.norm'_eq_one hQ.ne'
  have hp : 0 < (Q:ℝ) := by exact_mod_cast hQ
  let g := fun x : ℕ => f x * w^x
  have hg : (∑ x ∈ range Q, ‖g x‖^2) ≤ (Q:ℝ) := by
    calc
      _ ≤ ∑ _ ∈ range Q, (1:ℝ)^2 := by
        apply sum_le_sum
        intro x hx
        simp only [g, norm_mul, norm_pow, hw, one_pow, mul_one]
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hf x (mem_range.mp hx)) 2
      _ = _ := by simp
  have hs : (Q:ℝ) * (∑ y ∈ range Q, ‖corr Q f w y‖^2) ≤ (Q*ε)^2 * (Q*Q:ℝ) := by
    rw [← parseval Q z hz hn]
    calc
      _ ≤ (Q*ε)^2 * ∑ j ∈ range Q, ‖ft Q g ((conj z)^j)‖^2 := by
        rw [mul_sum]
        apply sum_le_sum
        intro j _
        have hj : ‖z^j‖ = 1 := by simp [norm_pow, hn]
        have hj' : (z^j)^Q = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
        have hbb := hb (conj (z^j)) (by simpa using hj)
        rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hp] at hbb
        rw [corr_ft Q f w _ hj' hj, norm_mul, Complex.norm_conj, mul_pow, ← map_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hbb 2) (sq_nonneg _)
      _ ≤ _ := by
        rw [parseval Q (conj z) (hz.map_of_injective (starRingEnd ℂ).injective) (by simpa using hn)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hp.le) (sq_nonneg _)
  simp only [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← mul_sum]
  change (Q:ℝ)⁻¹ * ((Q:ℝ)⁻¹ ^ 2 * ∑ y ∈ range Q, ‖corr Q f w y‖^2) ≤ ε^2
  field_simp
  apply le_of_mul_le_mul_left _ hp
  convert hs using 1 <;> ring
end Smith

