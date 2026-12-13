import JointAuto
import JointSubchar
import JointSubindex

open Finset ComplexConjugate
namespace Smith
noncomputable section

private def corrT (Q : ℕ) (f : ℕ → ℂ) (z : ℂ) (y : ℕ) : ℂ :=
  (Q:ℂ)⁻¹ * ∑ x ∈ range Q, f x * conj (f ((x+y)%Q)) * z^x

private theorem corrT_shift (Q : ℕ) (f : ℕ → ℂ) (z : ℂ) (D : ℕ) :
    (∑ y ∈ range Q, ‖corrT Q f z (y+D)‖^2) =
    ∑ y ∈ range Q, ‖corrT Q f z y‖^2 := by
  let g := fun y => ‖corrT Q f z y‖^2
  have hg : ∀ y, g (Q+y) = g y := by
    intro y
    simp only [g, corrT, show ∀ x, (x+(Q+y))%Q = (x+y)%Q from by
      intro x
      rw [show x+(Q+y) = x+y+Q by omega, Nat.add_mod_right]]
  change ∑ y ∈ range Q, g (y+D) = ∑ y ∈ range Q, g y
  simp_rw [show ∀ y, y+D = D+y from fun y => Nat.add_comm y D]
  have h := sum_range_add g D Q
  rw [Nat.add_comm D Q, sum_range_add g Q D] at h
  simp_rw [hg] at h
  linarith

private theorem corrT_factor (Q : ℕ) (hQ : 0 < Q) (f : ℕ → ℂ) (y C D : ℕ)
    (z : ℕ → ℂ)
    (hz : ∀ x t : ℕ, (∑ i ∈ range (Nat.gcd C Q), (z i)^x * conj ((z i)^t)) =
      if t % (Nat.gcd C Q) = x % (Nat.gcd C Q) then (Nat.gcd C Q:ℂ) else 0) :
    ((Q:ℂ)⁻¹ * (∑ x ∈ range Q, (Q:ℂ)⁻¹ * ∑ m ∈ range Q,
      f x * conj (f ((x+y)%Q)) * conj (f ((x+C*m)%Q)) * f ((x+C*m+y+D)%Q))) =
    ∑ i ∈ range (Nat.gcd C Q), corrT Q f (z i) y * conj (corrT Q f (z i) (y+D)) := by
  let d := Nat.gcd C Q
  let g := fun x => f x * conj (f ((x+y)%Q))
  let h := fun t => f t * conj (f ((t+(y+D))%Q))
  have e (x m : ℕ) :
      f x * conj (f ((x+y)%Q)) * conj (f ((x+C*m)%Q)) * f ((x+C*m+y+D)%Q)
        = g x * conj (h ((x+C*m)%Q)) := by
    simp only [g,h,map_mul,starRingEnd_self_apply,Nat.mod_add_mod]
    rw [← Nat.add_assoc (x+C*m) y D]
    ring
  simp_rw [e, ← mul_sum, subindex Q hQ C _ (fun t => conj (h t))]
  have H (x t : ℕ) : (if t % d = x % d then (d:ℂ) * conj (h t) else 0) =
      ∑ i ∈ range d, (z i)^x * conj ((z i)^t) * conj (h t) := by
    rw [← sum_mul, hz]
    split <;> simp_all only [d,zero_mul]
  change (Q:ℂ)⁻¹ * ((Q:ℂ)⁻¹ * ∑ x ∈ range Q, (g x * ∑ t ∈ range Q,
    if t%d = x%d then (d:ℂ) * conj (h t) else 0)) = _
  simp_rw [H, mul_sum]
  rw [sum_comm]
  -- reorder index i before both x and t
  simp only [corrT,map_mul,map_sum,map_inv₀, map_natCast, mul_sum,sum_mul]
  -- normalize the three sums
  have perm (a : ℕ → ℕ → ℕ → ℂ) :
      (∑ t ∈ range Q, ∑ x ∈ range Q, ∑ i ∈ range d, a t x i) =
      ∑ i ∈ range d, ∑ x ∈ range Q, ∑ t ∈ range Q, a t x i := by
    rw [sum_comm]
    simp_rw [show ∀ x, (∑ t ∈ range Q, ∑ i ∈ range d, a t x i) =
      ∑ i ∈ range d, ∑ t ∈ range Q, a t x i from fun _ => sum_comm]
    rw [sum_comm]
  rw [perm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro t _
  simp only [g,h,map_mul]
  ring

theorem joint_twist (Q : ℕ) (hQ : 0 < Q) (f : ℕ → ℂ) (hf : ∀ x < Q, ‖f x‖ ≤ 1)
    (ε : ℝ) (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖((Q:ℂ)⁻¹ * ∑ x ∈ range Q, f x * z^x)‖ ≤ ε)
    (C D : ℕ) :
    (Q:ℝ)⁻¹ * (∑ y ∈ range Q, ‖((Q:ℂ)⁻¹ * (∑ x ∈ range Q, (Q:ℂ)⁻¹ * ∑ m ∈ range Q,
      f x * conj (f ((x+y)%Q)) * conj (f ((x+C*m)%Q)) * f ((x+C*m+y+D)%Q)))‖) ≤
      (Nat.gcd C Q : ℝ)* ε^2 := by
  obtain ⟨z,hz,hh⟩ := subchar (Nat.gcd C Q) (Nat.gcd_pos_of_pos_right C hQ)
  simp_rw [corrT_factor Q hQ f _ C D z hh]
  calc
    _ ≤ (Q:ℝ)⁻¹ * (∑ y ∈ range Q, ∑ i ∈ range (Nat.gcd C Q),
        (‖corrT Q f (z i) y‖^2 + ‖corrT Q f (z i) (y+D)‖^2)/2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro y _
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_conj]
      nlinarith [sq_nonneg (‖corrT Q f (z i) y‖ - ‖corrT Q f (z i) (y+D)‖)]
    _ = ∑ i ∈ range (Nat.gcd C Q), (Q:ℝ)⁻¹ * ∑ y ∈ range Q, ‖corrT Q f (z i) y‖^2 := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← sum_div,sum_add_distrib,corrT_shift]
      ring
    _ ≤ ∑ _i ∈ range (Nat.gcd C Q), ε^2 := by
      exact sum_le_sum fun i _ => joint_auto Q hQ f hf ε hb (z i) (hz i)
    _ = _ := by simp
end
end Smith

