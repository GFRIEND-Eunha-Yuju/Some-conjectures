import Mathlib
open Filter Asymptotics
namespace Guy

-- A monotone derivative gives both quadrature bounds with one telescoping sum.
noncomputable def F (x : ℝ) : ℝ := x * Real.log x - x
private noncomputable def G (x : ℝ) := F (x + 1) - F x
private noncomputable def H (x : ℝ) := x * F x / 2 - x^2/4
private noncomputable def P (x : ℝ) := H (x+1) - H x

private theorem contF : Continuous F := by
  unfold F
  exact Real.continuous_mul_log.sub continuous_id

private theorem contP : Continuous P := by
  unfold P H
  have := contF
  fun_prop

private theorem derivF {x : ℝ} (hx : 0 < x) : HasDerivAt F (Real.log x) x := by
  unfold F
  convert ((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx.ne')).sub (hasDerivAt_id' x) using 1
  field_simp
  ring

private theorem derivH {x : ℝ} (hx : 0 < x) : HasDerivAt H (F x) x := by
  unfold H
  convert (((hasDerivAt_id' x).mul (derivF hx)).div_const 2).sub
    (((hasDerivAt_id' x).pow 2).div_const 4) using 1
  unfold F
  ring

private theorem derivP {x : ℝ} (hx : 0 < x) : HasDerivAt P (G x) x := by
  unfold P G
  simpa using! ((derivH (show 0 < x+1 by linarith)).comp x ((hasDerivAt_id' x).add_const 1)).sub (derivH hx)

private theorem derivG {x : ℝ} (hx : 0 < x) : HasDerivAt G (Real.log (x+1) - Real.log x) x := by
  unfold G
  simpa using! ((derivF (show 0 < x+1 by linarith)).comp x ((hasDerivAt_id' x).add_const 1)).sub (derivF hx)


private theorem monoG {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : G x ≤ G y := by
  have hc : Continuous G := by unfold G; have := contF; fun_prop
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope G (fun z => Real.log (z+1) - Real.log z)
    h hc.continuousOn (fun _ hz => derivG (hx.trans_lt hz.1))
  have hh := Real.log_le_log (hx.trans_lt hc.1) (show c ≤ c+1 by linarith)
  have hd := (eq_div_iff (sub_pos.mpr h).ne').mp he
  nlinarith

private theorem step (n : ℕ) (hn : 0 < (n : ℝ)) (i : ℕ) :
    G (i/n) ≤ n * (P ((↑(i+1 : ℕ):ℝ)/n) - P (i/n)) ∧
    n * (P ((↑(i+1 : ℕ):ℝ)/n) - P (i/n)) ≤ G ((↑(i+1 : ℕ):ℝ)/n) := by
  have hx : 0 ≤ (i:ℝ)/n := by positivity
  have h : (i:ℝ)/n < (↑(i+1 : ℕ):ℝ)/n := by
    apply div_lt_div_of_pos_right _ hn
    norm_num
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope P G h contP.continuousOn
    (fun _ hz => derivP (hx.trans_lt hz.1))
  rw [← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_div, div_inv_eq_mul, mul_comm] at he
  rw [Nat.cast_add, Nat.cast_one, ← he]
  rw [Nat.cast_add, Nat.cast_one] at hc
  exact ⟨monoG hx hc.1, monoG (hx.trans hc.1.le) hc.2⟩

theorem sum_expansion : (fun n : ℕ => (∑ i : Fin n, (F ((i.val+1+n:ℝ)/n) - F ((i.val+1:ℝ)/n))) - n*(2*Real.log 2 - 3/2)) =O[atTop] (fun _ => (1:ℝ)) := by
  apply isBigO_iff.mpr
  refine ⟨G 1 - G 0, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have lo := Finset.sum_le_sum (s := Finset.range n) (fun i _ => (step n hn' i).1)
  have hi := Finset.sum_le_sum (s := Finset.range n) (fun i _ => (step n hn' i).2)
  have e := Finset.sum_range_sub (fun i => G ((i:ℝ)/n)) n
  rw [Finset.sum_sub_distrib] at e
  have e' := Finset.sum_range_sub (fun i => P ((i:ℝ)/n)) n
  rw [← Finset.mul_sum, e'] at lo hi
  simp only [Nat.cast_zero, zero_div, div_self hn'.ne'] at lo hi e
  have hP : P 1 - P 0 = 2*Real.log 2 - 3/2 := by norm_num [P,H,F]; ring
  rw [hP] at lo hi
  have eq : (∑ i : Fin n, (F ((i.val+1+n:ℝ)/n) - F ((i.val+1:ℝ)/n))) =
      ∑ i ∈ Finset.range n, G ((↑(i+1 : ℕ):ℝ)/n) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => G ((↑(i+1 : ℕ):ℝ)/n))]
    apply Finset.sum_congr rfl
    intro i _
    simp only [G, Nat.cast_add, Nat.cast_one, add_div, div_self hn'.ne']
  rw [eq, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hi)]
  linarith
end Guy


