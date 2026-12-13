import DegreePi
open Filter Asymptotics Finset
namespace Guy
theorem uniform_deg (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
      |(deg i : ℝ) - n / Real.log n| ≤ ε * (n / Real.log n) := by
  filter_upwards [uniform_pi (ε/12) (by positivity), eventually_ge_atTop 2] with n hn hn2
  intro i
  have hh := hn (i.val + 1 + n) (by omega)
  have hl := hn (i.val + 1) (by omega)
  rw [← deg_pi] at hh
  push_cast at hh hl
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  rw [← mul_div_assoc, le_div_iff₀ hlog]
  rw [← abs_of_pos hlog, ← abs_mul, abs_of_pos hlog, sub_mul, div_mul_cancel₀ _ hlog.ne']
  rw [abs_le] at hh hl ⊢
  constructor <;> linarith

theorem D_equiv : (fun n : ℕ => D n) ~[atTop] (fun n => (n : ℝ) / Real.log n) := by
  apply isLittleO_iff.mpr
  intro ε he
  filter_upwards [uniform_deg ε he, eventually_ge_atTop 2] with n hn hn2
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_pos (div_pos hn0 hlog)]
  unfold D
  rw [div_sub' hn0.ne', abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
  have h := (abs_sum_le_sum_abs (fun i : Fin n => (deg i:ℝ) - n / Real.log n) univ).trans
    (sum_le_sum (s:=univ) (fun i _ => hn i))
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  convert h using 1 <;> ring_nf
end Guy

