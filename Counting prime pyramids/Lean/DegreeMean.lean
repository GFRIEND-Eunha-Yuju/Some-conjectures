import DegreeSharp
import DegreeSum

open Filter Asymptotics Finset
namespace Guy

noncomputable def dg {n : ℕ} (i : Fin n) : ℝ :=
  F ((i.val+1+n:ℝ)/n) - F ((i.val+1:ℝ)/n)

theorem degree_sharp (hp : SharpPNT) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
      |(deg i : ℝ) * Real.log n^3 - ((n : ℝ)*Real.log n^2 - n*Real.log n*dg i)| ≤ C*n := by
  obtain ⟨C,hC,h⟩ := pi_uniform_sharp hp
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with n hn hn2
  intro i
  have hh := hn (i.val + 1 + n) (by omega) (by omega)
  have hl := hn (i.val + 1) (by omega) (by omega)
  rw [← deg_pi] at hh
  push_cast at hh hl
  have h0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have eq : (n:ℝ) * Real.log n * dg i =
      Real.log n * (((i.val:ℝ)+1+n) * (Real.log ((i.val:ℝ)+1+n) - Real.log n - 1) -
        ((i.val:ℝ)+1) * (Real.log ((i.val:ℝ)+1) - Real.log n - 1)) := by
    unfold dg F
    rw [Real.log_div (by positivity) h0.ne', Real.log_div (by positivity) h0.ne']
    field_simp

  rw [eq]
  rw [abs_le] at hh hl ⊢
  constructor <;> linarith

theorem D_sharp_of_pnt (hp : SharpPNT) :
    (fun n : ℕ => D n - n / Real.log n * (1 + (3/2 - 2*Real.log 2)/Real.log n)) =O[atTop]
    (fun n => (n:ℝ)/Real.log n^3) := by
  obtain ⟨C,hC,h⟩ := degree_sharp hp
  obtain ⟨B,hB,h'⟩ := sum_expansion.exists_pos
  apply isBigO_iff.mpr
  refine ⟨C+B, ?_⟩
  filter_upwards [h, h'.bound, eventually_ge_atTop 2] with n hn hs h2
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast h2)
  have hm := (abs_sum_le_sum_abs (fun i : Fin n => (deg i : ℝ) * Real.log n^3 -
    ((n : ℝ)*Real.log n^2 - n*Real.log n*dg i)) univ).trans
    (sum_le_sum (s:=univ) (fun i _ => hn i))
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul, ← Finset.mul_sum] at hm
  simp only [Real.norm_eq_abs, abs_one,mul_one] at hs
  change |(∑ i : Fin n, dg i) - n*(2*Real.log 2 - 3/2)| ≤ B at hs
  have ht := mul_le_mul_of_nonneg_left hs (show 0 ≤ (n:ℝ)*Real.log n by positivity)
  rw [← abs_of_pos (mul_pos hn0 hlog), ← abs_mul, abs_of_pos (mul_pos hn0 hlog)] at ht
  have hu := mul_le_mul_of_nonneg_left (show Real.log n ≤ n by
    linarith [Real.log_le_sub_one_of_pos hn0]) (show 0 ≤ (n:ℝ)*B by positivity)
  simp only [Real.norm_eq_abs, abs_of_pos (show 0 < (n:ℝ)/Real.log n^3 by positivity)]
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), ← abs_of_pos (pow_pos hlog 3), ← abs_mul]
  apply le_of_mul_le_mul_left _ hn0
  rw [← abs_of_pos hn0, ← abs_mul, abs_of_pos hn0]
  unfold D
  rw [show (n:ℝ) * (((∑ i : Fin n, (deg i:ℝ))/n - n / Real.log n *
    (1 + (3/2 - 2*Real.log 2)/Real.log n)) * Real.log n^3) =
    (∑ i : Fin n, (deg i:ℝ)) * Real.log n^3 - (n:ℝ)^2 *
      (Real.log n^2 + (3/2-2*Real.log 2)*Real.log n) by field_simp]
  rw [abs_le] at hm ht ⊢
  constructor <;> linarith

end Guy


