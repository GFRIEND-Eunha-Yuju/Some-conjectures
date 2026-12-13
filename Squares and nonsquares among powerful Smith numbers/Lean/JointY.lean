import JointTwist

open Finset ComplexConjugate
namespace Smith

private theorem y_fiber (P V Q L y : ℕ) (hp : 0 < P) (hv : 0 < V) (hq : 0 < Q)
    (hpq : P*Q ≤ V) :
    ((range L).filter (fun j => P*j*Q/V = y)).card * (P*Q) ≤ 2*V := by
  let a := P*Q
  have ha : 0 < a := Nat.mul_pos hp hq
  have hex : ∃ i : ℕ, y*V ≤ i*a := ⟨y*V, Nat.le_mul_of_pos_right _ ha⟩
  let lo := Nat.find hex
  let hi := (y+1)*V/a
  have sub : (range L).filter (fun j => P*j*Q/V = y) ⊆ Ico lo (hi+1) := by
    intro j hj
    have he := (mem_filter.mp hj).2
    rw [show P*j*Q = j*a by dsimp [a]; ring] at he
    have hd := Nat.div_mul_le_self (j*a) V
    have hb := Nat.mod_lt (j*a) hv
    have hm := Nat.mod_add_div (j*a) V
    rw [Nat.mul_comm V,he] at hm
    rw [he] at hd
    apply mem_Ico.mpr
    constructor
    · exact Nat.find_min' hex hd
    · apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le ha).mpr
      rw [Nat.add_mul, one_mul]
      omega
  have hc := Nat.mul_le_mul_right a (card_le_card sub)
  rw [Nat.card_Ico, Nat.sub_mul, Nat.add_mul, one_mul] at hc
  have hb := Nat.div_mul_le_self ((y+1)*V) a
  change hi*a ≤ (y+1)*V at hb
  rw [Nat.add_mul,one_mul] at hb
  have hm : y*V ≤ lo*a := Nat.find_spec hex

  have hr := Nat.mod_lt (y*V) ha
  change hi*a ≤ _ at hb

  change a ≤ V at hpq
  apply hc.trans
  rw [Nat.sub_le_iff_le_add]
  omega

private theorem y_blocks (f : ℕ → ℂ) (L Q : ℕ) :
    ∑ m ∈ range (L*Q), f m = ∑ j ∈ range L, ∑ r ∈ range Q, f (j*Q+r) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem y_sum (P V Q L : ℕ) (hp : 0 < P) (hv : 0 < V) (hq : 0 < Q)
    (hpq : P*Q ≤ V) (hpn : P*(L*Q) < V*Q) (F : ℕ → ℂ) :
    ‖∑ j ∈ range L, F (P*j*Q/V)‖ ≤
      2*(V:ℝ)/((P:ℝ)*Q) * ∑ y ∈ range Q, ‖F y‖ := by
  have he : ∑ j ∈ range L, ‖F (P*j*Q/V)‖ =
      ∑ y ∈ range Q, ((range L).filter (fun j => P*j*Q/V = y)).card * ‖F y‖ := by
    calc
      _ = ∑ j ∈ range L, ∑ y ∈ range Q, if P*j*Q/V = y then ‖F y‖ else 0 := by
        apply sum_congr rfl
        intro j hj
        have hmem : P*j*Q/V ∈ range Q := by
          rw [mem_range, Nat.div_lt_iff_lt_mul hv, Nat.mul_comm Q V, mul_assoc P]
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (mem_range.mp hj).le)) hpn
        simp [hmem]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        rw [← sum_filter]
        simp
  apply (norm_sum_le _ _).trans
  rw [he, mul_sum]
  apply sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (le_div_iff₀ (by positivity : 0 < (P:ℝ)*Q)).mpr
  exact_mod_cast y_fiber P V Q L y hp hv hq hpq

theorem joint_y (N P V Q : ℕ) (hn : 0 < N) (hp : 0 < P) (hv : 0 < V) (hq : 0 < Q)
    (hd : Q ∣ N) (hpn : P*N < V*Q) (hpq : P*Q ≤ V)
    (f : ℕ → ℂ) (hf : ∀ x < Q, ‖f x‖ ≤ 1) (ε : ℝ)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖((Q:ℂ)⁻¹ * ∑ x ∈ range Q, f x * z^x)‖ ≤ ε)
    (C D : ℕ)
    :
    ‖((N:ℂ)⁻¹ * ∑ m ∈ range N, (Q:ℂ)⁻¹ * ∑ x ∈ range Q,
      f x * conj (f ((x+P*(m/Q)*Q/V)%Q)) * conj (f ((x+C*m)%Q)) *
      f ((x+C*m+P*(m/Q)*Q/V+D)%Q))‖ ≤ 2*(V:ℝ)*Q/(P*N)*(Nat.gcd C Q)*ε^2 := by
  have ht := joint_twist Q hq f hf ε hb C D
  let H (y x m : ℕ) := f x * conj (f ((x+y)%Q)) * conj (f ((x+C*m)%Q)) * f ((x+C*m+y+D)%Q)
  let F (y : ℕ) := (Q:ℂ)⁻¹ * (∑ x ∈ range Q, (Q:ℂ)⁻¹ * ∑ m ∈ range Q, H y x m)
  change (Q:ℝ)⁻¹ * (∑ y ∈ range Q, ‖F y‖) ≤ _ at ht
  let L := N/Q
  have hl : L*Q = N := Nat.div_mul_cancel hd
  have hq' : (Q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have e : (∑ m ∈ range N, (Q:ℂ)⁻¹ * ∑ x ∈ range Q, H (P*(m/Q)*Q/V) x m) =
      (Q:ℂ) * ∑ j ∈ range L, F (P*j*Q/V) := by
    rw [← hl, y_blocks, mul_sum]
    apply sum_congr rfl
    intro j _
    change _ = (Q:ℂ) * ((Q:ℂ)⁻¹ * _)
    rw [mul_inv_cancel_left₀ hq', ← mul_sum, sum_comm]
    simp only [← mul_sum]
    congr 1
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro r hr
    have hdiv : (j*Q+r)/Q = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt (mem_range.mp hr), zero_add]
    have he (u : ℕ) : (x + C*(j*Q+r)+u)%Q = (x+C*r+u)%Q := by
      rw [show x+C*(j*Q+r)+u = x+C*r+u + C*j*Q by ring, Nat.add_mul_mod_self_right]
    have he' : (x+C*(j*Q+r))%Q = (x+C*r)%Q := by simpa using he 0
    dsimp only [H]
    rw [hdiv,he', Nat.add_assoc (x+C*(j*Q+r)), he, ← Nat.add_assoc]
  change ‖((N:ℂ)⁻¹ * ∑ m ∈ range N, (Q:ℂ)⁻¹ * ∑ x ∈ range Q, H (P*(m/Q)*Q/V) x m)‖ ≤ _
  rw [e,norm_mul,norm_inv,Complex.norm_natCast,norm_mul,Complex.norm_natCast]
  have hs := y_sum P V Q L hp hv hq hpq (by rwa [hl]) F
  calc
    _ ≤ (N:ℝ)⁻¹ * (Q * (2*(V:ℝ)/((P:ℝ)*Q) * ∑ y ∈ range Q, ‖F y‖)) := by gcongr
    _ = 2*(V:ℝ)*Q/(P*N) * ((Q:ℝ)⁻¹ * (∑ y ∈ range Q, ‖F y‖)) := by
      field_simp
    _ ≤ 2*(V:ℝ)*Q/(P*N) * ((Nat.gcd C Q : ℝ)*ε^2) := by gcongr
    _ = _ := by ring
end Smith
