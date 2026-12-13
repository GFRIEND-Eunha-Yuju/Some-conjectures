import JointParams

namespace Smith.J
open Filter Topology

private theorem rateAux (a b l g q u n : ℝ) (ha : 0 < a) (hl : 0 < l)
    (hn : 0 < n) (hg : 0 < g) (hu : 0 < u)
    (h₁ : b*l*g ≤ n) (h₂ : (q*g*g)^2 ≤ l) (h₃ : a*l*(q*g*g)^2 ≤ u) :
    2*b*l/n + 3*(100/g + 100*q*g*Real.sqrt (1/l + 2*a*l/u)) ≤ 902/g := by
  have h₄ : (q*g*g*Real.sqrt (1/l + 2*a*l/u))^2 ≤ 3 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_add, ← mul_div_assoc, ← mul_div_assoc]
    have hl' : (q*g*g)^2 * 1 / l ≤ 1 := by rw [div_le_iff₀ hl]; simpa using h₂
    have hu' : (q*g*g)^2 * (2*a*l) / u ≤ 2 := by rw [div_le_iff₀ hu]; linarith
    linarith
  have h₅ : q*g*g*Real.sqrt (1/l + 2*a*l/u) ≤ 2 := by nlinarith
  have h₆ : 2*b*l/n*g ≤ 2 := by rw [div_mul_eq_mul_div, div_le_iff₀ hn]; linarith
  rw [le_div_iff₀ hg, add_mul, mul_assoc 3, add_mul, div_mul_cancel₀ _ hg.ne']
  linarith

theorem growK : Tendsto K atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (10:ℕ))

theorem growN : Tendsto N atTop atTop := by
  refine tendsto_atTop_mono (f := K) ?_ growK
  intro k
  exact Nat.pow_le_pow_right (by decide : 0 < 10) (show k ≤ 10000*k by omega)

theorem growq (s : ℕ) : Tendsto (q s) atTop atTop := by
  refine tendsto_atTop_mono (f := id) ?_ tendsto_id
  intro k
  simp only [id, q]
  omega

private theorem g_limit (c : ℝ) : Tendsto (fun k => c/(G k : ℝ)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact tendsto_natCast_atTop_atTop.comp growK

theorem vanR : Tendsto (fun k => (R k : ℝ) / N k) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (g_limit 1)
    (fun k => by positivity) ?_
  intro k
  have hk : R k * G k ≤ N k := by
    unfold R G N
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [div_le_div_iff₀ (by unfold N; positivity) (by unfold G; positivity), one_mul]
  exact_mod_cast hk

private theorem paramAux (k s : ℕ) (hs : s ≤ k) :
    B k * L k * G k ≤ N k ∧ (Q s k * G k * G k)^2 ≤ L k ∧
      A k * L k * (Q s k * G k * G k)^2 ≤ U s k := by
  have ha : A k ≤ 10^(5*k) := by
    unfold A
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) k
  have hal : Nat.log 10 (A k) ≤ 5*k := by
    have h := Nat.pow_log_le_self 10 (show A k ≠ 0 by unfold A; positivity)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp (h.trans ha)
  have hq : q s k ≤ 107*k := by unfold q; omega
  constructor
  · unfold B L G N
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · unfold Q G L
    rw [← pow_add, ← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)) ?_
    unfold U Q W G L
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_mul, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem rate (s : ℕ) :
    Tendsto (fun k => 2*(B k:ℝ)*L k/N k + 3*(100/(G k:ℝ) +
      100*(Q s k:ℝ)*G k*Real.sqrt (1/(L k:ℝ)+(2*(A k:ℝ))*L k/U s k))) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (g_limit 902)
    (Eventually.of_forall fun k => by positivity) ?_
  filter_upwards [eventually_ge_atTop s] with k hk
  obtain ⟨h₁, h₂, h₃⟩ := paramAux k s hk
  apply rateAux
  · unfold A; positivity
  · unfold L; positivity
  · unfold N; positivity
  · unfold G; positivity
  · unfold U Q W; positivity
  · exact_mod_cast h₁
  · exact_mod_cast h₂
  · exact_mod_cast h₃

end Smith.J

