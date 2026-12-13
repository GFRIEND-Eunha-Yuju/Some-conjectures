
import JointParams
import JointGrowthArith

namespace Smith.J
open Filter

private theorem dmul {x y m n : ℕ} (hx : x ≤ 10^m) (hy : y ≤ 10^n) : x*y ≤ 10^(m+n) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

private theorem dadd {x y m n : ℕ} (hx : x ≤ 10^m) (hy : y ≤ 10^n) :
    x+y ≤ 10^(max m n + 1) := by
  have := hx.trans (Nat.pow_le_pow_right (by decide : 0 < 10) (le_max_left m n))
  have := hy.trans (Nat.pow_le_pow_right (by decide : 0 < 10) (le_max_right m n))
  rw [pow_succ]
  omega

set_option maxHeartbeats 700000 in
theorem growth (h b s : ℕ) (hh : 0<h) (hb : 0<b) (hs : 100*h < K s) :
    ∀ᶠ k : ℕ in atTop,
      U s k ∣ N k ∧ U s k ∣ B k ∧ G k ∣ W s k ∧ Q s k ∣ N k ∧ K s ∣ Q s k ∧
      K s * V s k = R k ∧ P h k * N k < V s k * Q s k ∧
      P h k * (Q s k + B k * L k) + A k * h^2 < V s k ∧
      Q s k ∣ B k ∧ Q s k ∣ R k ∧
      (∀ m < N k, ((P h k * (m / Q s k) * Q s k / V s k + D h b s k + 4:ℕ):ℝ) /
        Q s k ≤ 100*h/(K s:ℝ)) ∧
      (2*(V s k:ℝ)*Q s k/((P h k:ℝ)*N k)*(Nat.gcd (C b s k) (Q s k))) ≤
        100*(K s:ℝ)^2*b := by
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop b, eventually_ge_atTop h] with k hsk hbk hhk
  have ha : A k ≤ 10^(6*k) := by
    unfold A
    rw [show 6*k = 3*(2*k) by omega, pow_mul 10]
    exact Nat.pow_le_pow_left (by decide : 101 ≤ 10^3) _
  have hlog := Nat.log_mono_right (b := 10) ha
  rw [Nat.log_pow (by decide)] at hlog
  have hq : q s k ≤ 108*k := by unfold q; omega
  have hq' : 100*k ≤ q s k := by unfold q; omega
  have hK : K s * V s k = R k := by
    unfold K V B W R
    rw [← pow_add, ← pow_add, show s+(6000*k+(3900*k-s))=9900*k by omega]
  have hvq : V s k * Q s k = N k * 10^(Nat.log 10 (A k)) * K s := by
    unfold V B W Q q N K
    simp only [← pow_add]
    congr 1
    omega
  have hhp : h ≤ 10^k := hhk.trans (Nat.lt_pow_self (by decide : 1 < 10)).le
  have hbp : b ≤ 10^k := hbk.trans (Nat.lt_pow_self (by decide : 1 < 10)).le
  have hkp : K s ≤ 10^s := le_rfl
  have h2 : 2 ≤ 10^(1:ℕ) := by decide
  have h4 : 4 ≤ 10^(1:ℕ) := by decide
  have hsm : (2*A k*b*K s*h + 4)*K s ≤ Q s k := by
    apply (dmul (dadd (dmul (dmul (dmul (dmul h2 ha) hbp) hkp) hhp) h4) hkp).trans
    exact Nat.pow_le_pow_right (by decide) (show _ ≤ q s k by omega)
  have hc : (Q s k).Coprime (A k) := by
    unfold Q A
    exact ((by decide : Nat.Coprime 10 101).pow_left _).pow_right _
  have ha' : 0 < A k := by unfold A; positivity
  have hj := Nat.lt_pow_succ_log_self (by decide : 1 < 10) (A k)
  rw [pow_succ] at hj
  obtain ⟨hpn, hm, hg⟩ := growth_arith ha' (show 0 < N k by unfold N; positivity)
    (by positivity) (show 0 < K s by unfold K; positivity) hh hb
    (show 0 < V s k by unfold V B W; positivity)
    (show 0 < Q s k by unfold Q; positivity) hs (Nat.pow_log_le_self _ ha'.ne') hj hvq hsm hc
  refine ⟨?_, ?_, ?_, ?_, ?_, hK, hpn, ?_, ?_, ?_, hm, hg⟩
  · unfold U Q W N
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  · unfold U Q W B
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  · unfold G W
    exact pow_dvd_pow _ (by omega)
  · unfold Q N
    exact pow_dvd_pow _ (by omega)
  · unfold K Q q
    exact pow_dvd_pow _ (by omega)
  · unfold V B W P L Q
    rw [← pow_add 10 (6000*k) (3900*k-s), sq]
    have hqle : 10^q s k ≤ (10:ℕ)^(q s k) := le_rfl
    have hbl : (10:ℕ)^(6000*k)*10^(1000*k) ≤ 10^(6000*k+1000*k) := by rw [pow_add]
    apply lt_of_le_of_lt (dadd (dmul (dmul (dmul h2 ha) hhp) (dadd hqle hbl))
        (dmul ha (dmul hhp hhp)))
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · unfold Q B
    exact pow_dvd_pow _ (by omega)
  · unfold Q R
    exact pow_dvd_pow _ (by omega)

end Smith.J


