import Consequences

open Filter Real Asymptotics Topology

namespace PrimeRows

private noncomputable def corr : ℝ := 3/2 - 2 * log 2

noncomputable def principal (n : ℕ) : ℝ :=
  (n : ℝ) * (log n - log (log n) - 1 + (3/2 - 2 * log 2) / log n)

noncomputable def scale (n : ℕ) : ℝ := (n : ℝ) / log n ^ 2

private noncomputable def shifted (K L : ℝ) : ℝ :=
  L - log L - 1 + corr / L - K / L ^ 2

private theorem shiftedRange (K : ℝ) :
    ∀ᶠ L : ℝ in atTop, 0 < shifted K L ∧ shifted K L ≤ 2*L := by
  have hl : Tendsto (fun L : ℝ => log L / L) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have ha := (tendsto_const_nhds (x := corr)).div_atTop
    (tendsto_pow_atTop (by decide : 2 ≠ 0) (α := ℝ))
  have hb := (tendsto_const_nhds (x := K)).div_atTop
    (tendsto_pow_atTop (by decide : 3 ≠ 0) (α := ℝ))
  have ht := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hl).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop))).add ha).sub hb
  simp only [sub_zero, add_zero] at ht
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (Ioo_mem_nhds
    (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 2))] with L hL hh
  have he : shifted K L / L = 1 - log L / L - 1 / L + corr / L ^ 2 - K / L ^ 3 := by
    unfold shifted
    field_simp
  simp only [id_eq] at hh
  rw [← he] at hh
  exact ⟨by simpa using (lt_div_iff₀ hL).mp hh.1, ((div_lt_iff₀ hL).1 hh.2).le⟩

private theorem logLower {x : ℝ} (hx : -(1/2) ≤ x) :
    x - 2*x^2 ≤ log (1+x) := by
  have hp : 0 < 1+x := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have hh : (1+x)⁻¹ ≤ 1 - x + 2*x^2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]
  linarith

private theorem degreeLower {D : ℕ → ℝ}
    (hD : (fun n => D n - (n : ℝ) / log n * (1 + corr / log n)) =O[atTop]
      (fun n => (n : ℝ) / log n ^ 3)) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, shifted K (log n) ≤ log (D n) - 1 := by
  obtain ⟨B, hB, hb⟩ := hD.exists_pos
  let R := |corr| + B
  refine ⟨B + 2*R^2, ?_⟩
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_gt_atTop 1),
    ht.eventually (eventually_gt_atTop (2*R)), hb.bound] with n hn hL hR hd
  let L := log n
  let x := (corr - B/L)/L
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  change 1 < L at hL
  change 2*R < L at hR
  have hpos : 0 < L := by linarith
  have hx : |x| ≤ R/L := by
    unfold x R
    rw [abs_div, abs_of_pos hpos]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hpos.le
    rw [abs_of_pos (div_pos hB hpos)]
    exact add_le_add le_rfl (div_le_self hB.le hL.le)
  have hx' : -(1/2) ≤ x := by
    have : R/L < 1/2 := (div_lt_iff₀ hpos).mpr (by linarith)
    linarith [(abs_le.mp hx).1]
  have hd' : (n : ℝ)/L * (1+x) ≤ D n := by
    rw [Real.norm_of_nonneg (show 0 ≤ (n : ℝ) / log n ^ 3 by positivity), Real.norm_eq_abs] at hd
    have he : (n : ℝ)/L * (1+x) = (n : ℝ)/L * (1+corr/L) - B*(n/L^3) := by
      unfold x
      field_simp
      ring
    rw [he]
    exact sub_le_comm.mp (by linarith [(abs_le.mp hd).1] : _)
  have h1 := log_le_log (mul_pos (div_pos hp hpos) (by linarith : 0 < 1+x)) hd'
  rw [log_mul (by positivity) (by linarith), log_div hp.ne' hpos.ne'] at h1
  have hsq : x^2 ≤ (R/L)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have he : shifted (B + 2*R^2) L = log n - log L - 1 + x - 2*(R/L)^2 := by
    unfold shifted x L

    have : 0 < log n := hpos
    field_simp
    ring
  rw [he]
  linarith [logLower hx']

theorem positive_of_lower {A : ℕ → ℕ} {K : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, principal n - K * scale n ≤ log (A n)) :
    ∀ᶠ n in atTop, 0 < A n := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, ht.eventually (shiftedRange K), eventually_gt_atTop 0] with n hn hL hpos
  have he : principal n - K * scale n = n * shifted K (log n) := by
    unfold principal scale shifted corr
    ring
  rw [he] at hn
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, log_zero] at hn
  exact (not_lt.mpr hn) (mul_pos (by positivity) hL.1)

theorem passage {M D : ℕ → ℝ} {A : ℕ → ℕ} {C : ℝ}
    (hM : (fun n => M n - (n : ℝ)/2) =O[atTop] (fun n => (n : ℝ) / log n ^ 4))
    (hD : (fun n => D n - (n : ℝ) / log n * (1 + (3/2 - 2*log 2) / log n))
      =O[atTop] (fun n => (n : ℝ) / log n ^ 3))
    (h : ∀ᶠ n in atTop, 2 * M n * (log (D n) - 1) - C * scale n ≤ log (A n)) :
    (∃ K : ℝ, ∀ᶠ n in atTop, principal n - K * scale n ≤ log (A n)) ∧
    ∀ᶠ n in atTop, 0 < A n := by
  obtain ⟨K, hk⟩ := degreeLower hD
  obtain ⟨B, hB, hb⟩ := hM.exists_pos
  suffices hh : ∀ᶠ n in atTop, principal n - (K + 4*B + C) * scale n ≤ log (A n) from
    ⟨⟨_, hh⟩, positive_of_lower hh⟩
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h,hk,hb.bound,ht.eventually (shiftedRange K),
    ht.eventually (eventually_gt_atTop 1),
    (tendsto_pow_atTop (by decide : 4 ≠ 0) |>.comp ht).eventually
      (eventually_gt_atTop (2*B))] with n hn hd hm hs hL hg
  change 1 < log n at hL
  change 2 * B < log n ^ 4 at hg
  have hp : 0 < log n := by linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ (n : ℝ) / log n ^ 4 by positivity)] at hm
  have hm' := (abs_le.mp hm).1
  have hpos : 0 ≤ M n := by
    have : B * (n / log n ^ 4) ≤ (n : ℝ)/2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hg.le (Nat.cast_nonneg (α := ℝ) n)]
    linarith
  have he : principal n - (K + 4*B+C) * scale n =
      n * shifted K (log n) - 4*B*scale n - C*scale n := by
    unfold principal shifted corr scale
    ring
  have herr : 2 * B * (n / log n ^ 4) * shifted K (log n) ≤ 4 * B * scale n := by
    refine (mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ 2 * B * (n / log n ^ 4) by positivity)).trans ?_
    unfold scale
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hL.le (show 0 ≤ B * n by positivity)]
  rw [he]
  refine le_trans ?_ hn
  have ha := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*M n by positivity)
  have hx := mul_le_mul_of_nonneg_right hm' hs.1.le
  linarith

end PrimeRows

#print axioms PrimeRows.passage

