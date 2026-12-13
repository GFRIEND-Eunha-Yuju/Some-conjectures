import ShortDefs
open Filter Topology
namespace Walsh

private theorem dstep {A δ d x : ℝ} {h : ℕ} (ha : 1 ≤ A) (hδ : 0 ≤ δ)
    (_hd : 0 ≤ d) (_hx : 0 ≤ x) (hx' : x ≤ 1 + δ*d)
    (he : d ≤ x * (A + 2*A*h))
    (hs : 4*A*((h:ℝ)+1)^2*δ ≤ 1) : d ≤ 2*A*((h:ℝ)+1) := by
  have ha' : 0 < A := by linarith
  let b := A + 2*A*h
  let t := 2*A*((h:ℝ)+1)
  have hb : 0 ≤ b := by unfold b; positivity
  have hsmall : δ*t*b ≤ A := by
    calc
      _ ≤ A*(4*A*((h:ℝ)+1)^2*δ) := by
        unfold b t
        nlinarith [show 0 ≤ 2*δ*A^2*((h:ℝ)+1) by positivity]
      _ ≤ A := by simpa using mul_le_mul_of_nonneg_left hs ha'.le
  have ht : 2*A ≤ t := by unfold t; nlinarith [(show 0 ≤ A*(h:ℝ) by positivity)]
  have hlt : δ*b < 1 := by
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ t by linarith)]
  have he' : d ≤ (1+δ*d)*b := he.trans (mul_le_mul_of_nonneg_right hx' hb)
  change d ≤ t
  have ht' : t = b + A := by unfold b t; ring
  by_contra! hn
  nlinarith [mul_lt_mul_of_pos_right hlt (sub_pos.mpr hn)]

theorem shortDiff {ρ δ : ℝ} (hr : 0 < ρ) (hd : 0 ≤ δ)
    (N : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hS : S N f ρ ≤ 1) :
    S N f (ρ*(1+δ)) ≤ 1 + δ * D N f (ρ*(1+δ)) := by
  let x := ρ*(1+δ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hp : ∀ n : ℕ, x^n ≤ ρ^n + δ*(n:ℝ)*x^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hmono : ρ^n ≤ x^n := pow_le_pow_left₀ hr.le (by unfold x; nlinarith) _
      have heq : ρ^n * x = ρ^(n+1) + δ*(ρ^n*ρ) := by unfold x; ring
      have hmm : ρ^(n+1) ≤ x^(n+1) := pow_le_pow_left₀ hr.le (by unfold x; nlinarith) _
      push_cast
      rw [pow_succ, pow_succ] at hmm
      rw [pow_succ] at heq
      rw [pow_succ, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih hx, mul_le_mul_of_nonneg_left hmm hd]
  refine le_trans ?_ (add_le_add hS le_rfl)
  unfold S D
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have ht := mul_le_mul_of_nonneg_left (hp i) (hf i)
  change f i * x^i ≤ f i * ρ^i + δ * ((i:ℝ)*f i*x^i)
  linarith

theorem shortDControl (δ A : ℝ) (s d : ℕ → ℝ)
    (ha : 1 ≤ A) (hδ : 0 ≤ δ)
    (hd : ∀ h, 0 ≤ d h) (hx : ∀ h, 0 ≤ s h) (hx' : ∀ h, s h ≤ 1 + δ*d h)
    (he : ∀ h, d (h+1) ≤ s (h+1) * (A + d h))
    (h0 : d 0 ≤ s 0)
    (H : ℕ) (hs : 4*A*((H:ℝ)+1)^2*δ ≤ 1) : s H ≤ 2 := by
  have ha' : 0 < A := by linarith
  have induct : ∀ h : ℕ, h ≤ H → d h ≤ 2*A*((h:ℝ)+1) := by
    intro h
    induction h with
    | zero =>
      intro hle
      apply dstep ha hδ (hd 0) (hx 0) (hx' 0)
      · simp only [Nat.cast_zero, mul_zero, add_zero]
        exact h0.trans (by simpa using mul_le_mul_of_nonneg_left ha (hx 0))
      · refine le_trans ?_ hs
        gcongr
    | succ h ih =>
      intro hle
      apply dstep ha hδ (hd _) (hx _) (hx' _)
      · refine (he h).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (hx _))
        push_cast
        exact ih (by omega)
      · refine le_trans ?_ hs
        gcongr
  refine (hx' _).trans ?_
  have hb := mul_le_mul_of_nonneg_left (induct H le_rfl) hδ
  have hcmp : δ * (2*A*((H:ℝ)+1)) ≤ 4*A*((H:ℝ)+1)^2*δ := by
    nlinarith [show 0 ≤ 2*A*δ*((H:ℝ)+1)*(2*(H:ℝ)+1) by positivity]
  linarith
end Walsh

