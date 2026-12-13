import Mathlib
open Real Filter
namespace Q404
set_option maxHeartbeats 800000
theorem weights_error (K : ℝ) (_hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    let h := ⌊(N:ℝ)/log N ^4⌋₊
    let M := N/2-h
    let k := ⌊log N ^12⌋₊
    let J := ⌊log N ^9⌋₊
    let δ := K/log N
    0 < J ∧ 0 < h ∧ 0 < M ∧ δ ≤ 1/2 ∧
    ∀ r : ℕ, (M:ℝ)*(1+log r)/r ≤ N/log N ^ 2 →
      2*((M:ℝ)*δ^2+M*(1+log r)/r) + (↑(2*(2*h+k+M/J+2):ℕ):ℝ)*log ((N:ℝ)+1)
        + log 16 ≤ C * ((N:ℝ)/log N ^ 2) := by
  refine ⟨2*K^2+50,by positivity,?_⟩
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpow := (isLittleO_pow_log_id_atTop (n := 16)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually (eventually_ge_atTop 2),
    hlog.eventually (eventually_ge_atTop (2*K)), hpow.bound (show (0:ℝ)<1 by norm_num),
    eventually_ge_atTop 8] with N h2 hK hp h8
  let L := log N
  change 2 ≤ L at h2
  change 2*K ≤ L at hK
  have hL : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  change ‖L^16‖ ≤ 1 * ‖(N:ℝ)‖ at hp
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),one_mul] at hp
  have hN : (8:ℝ) ≤ N := by exact_mod_cast h8
  have h4 : L^4 ≤ N := (pow_le_pow_right₀ h1 (show 4 ≤ 16 by decide)).trans hp
  have h4' : 16 ≤ L^4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 4]
  let h := ⌊(N:ℝ)/L^4⌋₊
  let M := N/2-h
  let k := ⌊L^12⌋₊
  let J := ⌊L^9⌋₊
  have hh : 0 < h := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr h4)
  have hhb : (h:ℝ) ≤ N/L^4 := Nat.floor_le (by positivity)
  have hhsmall : (h:ℝ)*16 ≤ N := by
    exact (mul_le_mul_of_nonneg_left h4' (Nat.cast_nonneg h)).trans
      ((le_div_iff₀ (by positivity)).mp hhb)
  have hM : 0 < M := by
    have : h*16 ≤ N := by exact_mod_cast hhsmall
    unfold M
    omega
  have hMN : (M:ℝ) ≤ N := by
    exact_mod_cast (show M ≤ N by unfold M; omega)
  have hJ4 : L^4 ≤ J := by
    have ht : L^9 < (J:ℝ)+1 := Nat.lt_floor_add_one _
    have hu := pow_le_pow_right₀ h1 (show 5 ≤ 9 by decide)
    rw [show L^5 = L^4*L by ring] at hu
    nlinarith
  have hJ : 0 < J := by exact_mod_cast (show (0:ℝ) < J by linarith)
  have hmj : (↑(M/J):ℝ) ≤ N/L^4 := by
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hJ4 (Nat.cast_nonneg _)).trans (le_trans ?_ hMN)
    exact_mod_cast Nat.div_mul_le_self M J
  have hkb : (k:ℝ) ≤ N/L^4 := by
    apply le_trans (Nat.floor_le (by positivity : 0 ≤ L^12))
    rw [le_div_iff₀ (by positivity),← pow_add]
    exact hp
  have hsum : (↑(2*(2*h+k+M/J+2):ℕ):ℝ) ≤ 12 * (N/L^4) := by
    have hbase := (one_le_div (by positivity : 0 < L^4)).mpr h4
    push_cast
    linarith
  have hlogn : log ((N:ℝ)+1) ≤ 2 * L := by
    change _ ≤ 2 * log (N:ℝ)
    rw [← Nat.cast_ofNat (n := 2),← Real.log_pow]
    exact log_le_log (by positivity) (by nlinarith)
  have herr : (↑(2*(2*h+k+M/J+2):ℕ):ℝ)*log ((N:ℝ)+1) ≤ 24 * ((N:ℝ)/L^2) := by
    refine (mul_le_mul hsum hlogn (log_nonneg (by linarith)) (by positivity)).trans ?_
    field_simp
    nlinarith
  have hdelta : (M:ℝ)*(K/L)^2 ≤ K^2 * (N/L^2) := by
    rw [div_pow]
    convert mul_le_mul_of_nonneg_right hMN (show 0 ≤ K^2/L^2 by positivity) using 1
    ring
  have hl16 : log 16 ≤ 16 * ((N:ℝ)/L^2) := by
    have := (one_le_div (by positivity : 0 < L^2)).mpr
      ((pow_le_pow_right₀ h1 (show 2 ≤ 16 by decide)).trans hp)
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]
  refine ⟨hJ,hh,hM,(div_le_iff₀ hL).mpr (by linarith),?_⟩
  intro r hr
  change (M:ℝ)*(1+log r)/r ≤ N/L^2 at hr
  change 2*((M:ℝ)*(K/L)^2+M*(1+log r)/r) + (↑(2*(2*h+k+M/J+2):ℕ):ℝ)*log ((N:ℝ)+1)
    + log 16 ≤ (2*K^2+50) * ((N:ℝ)/L^2)
  linarith only [hdelta,hr,herr,hl16,show 0 ≤ (N:ℝ)/L^2 by positivity]
end Q404
