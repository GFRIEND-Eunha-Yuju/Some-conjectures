import JointCombo
import JointY
import JointBias
import JointLinearize
import JointGrowth
import JointUnion
import JointDecay

open Filter ComplexConjugate Finset
namespace Smith.J
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

theorem decay (d : ℕ) (hd : d = 1 ∨ d = 27) (t : Fin 14 → ℕ)
    (ht : ∀ i, (t i).Prime) (hlt : ∀ i, 5 < t i) (hi : Function.Injective t)
    (a : Fin 14 → ZMod 14) (ha : a ≠ 0) (h b : ℕ) (hh : 0 < h) (hb : 0 < b)
    :
    Tendsto (fun k => (N k:ℂ)⁻¹ * ∑ m ∈ Finset.range (N k),
      corr (fun n => phase (fun i => d * t i ^ 2) a (A k * n^2)) h (b*R k) m)
    atTop (nhds 0) := by
  let c := fun i => d*t i^2
  let f := phase c a
  have fn (x : ℕ) : ‖f x‖ = 1 := by simp [f, phase, ZMod.stdAddChar_apply]
  have cp (i : Fin 14) : Nat.Coprime (c i) 10 := by
    have h1 : Nat.Coprime d 10 := by rcases hd with rfl | rfl <;> decide
    have h2 : Nat.Coprime (t i) 10 := by
      rw [show (10 : ℕ) = 2 * 5 by rfl]
      apply Nat.Coprime.mul_right
      · exact (ht i).coprime_iff_not_dvd.mpr (fun hdv => by have := Nat.le_of_dvd (by decide : 0 < 2) hdv; have := hlt i; omega)
      · exact (ht i).coprime_iff_not_dvd.mpr (fun hdv => by have := Nat.le_of_dvd (by decide : 0 < 5) hdv; have := hlt i; omega)
    exact h1.mul_left (h2.pow_left 2)
  let M := ∑ i, (2*((c i:ℝ)+1)*(100*h) + 8*(c i:ℝ))
  apply decay_limit h b hb _ M
  intro s hs ε he
  filter_upwards [growth h b s hh hb hs, (growq s).eventually (joint_bias d hd t ht hlt hi a ha he)] with k hg hbi
  obtain ⟨hun,hub,hgw,hqn,hkq,hr,hpn,hy,hqb,hqr,hbad,hmul⟩ := hg
  have hn : 0 < N k := by unfold N; positivity
  have ha' : 0 < A k := by unfold A; positivity
  have hb' : 0 < B k := by unfold B; positivity
  have hl : 0 < L k := by unfold L; positivity
  have hw : 0 < W s k := by unfold W; positivity
  have hq : 0 < Q s k := by unfold Q; positivity
  have hk : 0 < K s := by unfold K; positivity
  have hu : 0 < U s k := Nat.mul_pos hq hw
  have hv : 0 < V s k := Nat.mul_pos hb' hw
  have hp : 0 < P h k := by unfold P; positivity
  have hg : 0 < G k := by unfold G; positivity
  let Y := fun m => P h k * (m / Q s k) * Q s k / V s k
  let Z := fun m => C b s k * m
  let F := corr (fun n => f (A k * n^2)) h (b*R k)
  let g := fun m x => cyc f (Q s k) x (Y m) (Z m) (D h b s k)
  let e := fun m x => Bad c (K s) (Q s k) x (Y m) (Z m) (D h b s k)
  have hf : ∀ m, ‖F m‖ ≤ 1 := by intro m; simp [F,corr,fn]
  have hff : ∀ m x, ‖g m x‖ ≤ 1 := by intro m x; simp [g,cyc,fn]
  have hee : ∀ m < N k, (((range (Q s k)).filter (e m)).card:ℝ)/Q s k ≤ M/(K s:ℝ) := by
    intro m hm
    apply joint_union c (K s) (Q s k) (Y m) (Z m) (D h b s k) hk hq hkq
      (fun i => (cp i).pow_right (q s k)) (100*h)
    have ee := hbad m hm
    push_cast at ee
    exact ee
  have hx : ∀ m < N k, ∀ j < L k,
      let X := A k*(m+B k*j)^2/(B k*W s k)%Q s k
      ¬ e m X → F (m+B k*j) = g m X := by
    intro m _ j hj X good
    apply pass c a (A k) (B k) (V s k) (K s) (Q s k) (R k) h b (L k) m j
      hv hk hq hkq hr hqb hqr hy hj
      ⟨6000*k+(3900*k-s), by unfold V B W; rw [pow_add]⟩ ⟨s,rfl⟩ ⟨q s k,rfl⟩
    exact fun i => Classical.byContradiction (fun bad => good ⟨i, bad⟩)
  have hlin := joint_linearize (N k) (U s k) (W s k) (Q s k) (A k) (L k)
    (B k) (G k) rfl hun hn hu ha' hl hb' hub hg hgw F hf g hff e (M/K s) hee hx
  have hpq : P h k * Q s k ≤ V s k := by
    rw [mul_add] at hy
    omega
  have hu' := joint_y (N k) (P h k) (V s k) (Q s k) hn hp hv hq hqn hpn hpq f
    (fun x _ => (fn x).le) ε (fun z hz => (hbi z hz).le) (C b s k) (D h b s k)
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add hlin (hu'.trans (mul_le_mul_of_nonneg_right hmul (sq_nonneg ε))))
end Smith.J

