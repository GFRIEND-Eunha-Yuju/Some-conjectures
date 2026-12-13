import UpperBulkScale
import UpperEmbed
import DegreeMean
import DegreeSharpPNT

open Filter Finset Real Asymptotics
namespace Q404

lemma uniform_dg : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ i : Fin n, |Guy.dg i| ≤ B := by
  have hf : Continuous Guy.F := Real.continuous_mul_log.sub continuous_id
  obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Set.Icc (0:ℝ) 2) hf.continuousOn
  refine ⟨2 * |b|, by positivity, ?_⟩
  intro n i
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hi : (i.val:ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hl : ((i.val:ℝ)+1)/n ∈ Set.Icc (0:ℝ) 2 :=
    ⟨by positivity, (div_le_iff₀ hn).mpr (by linarith)⟩
  have hu : ((i.val:ℝ)+1+n)/n ∈ Set.Icc (0:ℝ) 2 :=
    ⟨by positivity, (div_le_iff₀ hn).mpr (by linarith)⟩
  have a := hb _ hl
  have d := hb _ hu
  simp only [Real.norm_eq_abs] at a d
  apply le_trans (abs_sub _ _)
  linarith [le_abs_self b]

theorem rows_near :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ i : Fin (bulk n),
      |(∑ j, (adj n i j : ℝ)) - (n:ℝ)/log n| ≤ C * ((n:ℝ)/log n^2) := by
  obtain ⟨B,hB,hb⟩ := uniform_dg
  obtain ⟨C,hC,hc⟩ := Guy.degree_sharp Guy.pi_sharp
  refine ⟨4+C+B, by positivity, ?_⟩
  filter_upwards [reserve_size,hc,log_large 1] with n hr hd hl
  intro i
  let k : Fin n := ⟨2*(reserve n+i.val),embed n i⟩
  have hp : 0 < log n := by linarith
  have h4 : (n:ℝ)/log n^4 ≤ n/log n^2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_right₀ hl (by norm_num)
  have h1 : |(∑ j, (adj n i j : ℝ)) - (Guy.deg k:ℝ)| ≤ 4*((n:ℝ)/log n^2) :=
    (row_diff n i).trans (by linarith)
  have h2 : |(Guy.deg k:ℝ) - (n:ℝ)/log n| ≤ (C+B)*((n:ℝ)/log n^2) := by
    apply le_of_mul_le_mul_right _ (show 0 < log n ^ 3 by positivity)
    rw [show |(Guy.deg k:ℝ) - (n:ℝ)/log n| * log n^3 = |((Guy.deg k:ℝ) - (n:ℝ)/log n) * log n^3| by rw [abs_mul,abs_of_pos (show 0 < log n ^ 3 by positivity)]]
    have he : ((Guy.deg k:ℝ) - (n:ℝ)/log n) * log n^3 =
        (Guy.deg k:ℝ)*log n^3 - ((n:ℝ)*log n^2 - n*log n*Guy.dg k) - n*log n*Guy.dg k := by
      field_simp
      ring
    rw [he,show (C+B)*((n:ℝ)/log n^2)*log n^3 = (C+B)*n*log n by field_simp]
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (n:ℝ)*log n by positivity)]
    have hh := mul_le_mul_of_nonneg_left (hb n k) (show 0 ≤ (n:ℝ)*log n by positivity)
    linarith [hd k,mul_le_mul_of_nonneg_left hl (show 0 ≤ C*n by positivity)]
  exact (abs_sub_le _ (Guy.deg k:ℝ) _).trans (by linarith)
end Q404

