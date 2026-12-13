import JointShift
import JointLin

namespace Smith
open Finset

private theorem mean_error (N : ℕ) (f g d : ℕ → ℂ)
    (h : ∀ i < N, ‖f i - g i‖ ≤ 2 * (d i).re) :
    ‖(N:ℂ)⁻¹ * (∑ i ∈ range N, f i) - (N:ℂ)⁻¹ * (∑ i ∈ range N, g i)‖ ≤
      2 * ((N:ℂ)⁻¹ * (∑ i ∈ range N, d i)).re := by
  rw [← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  have hh : ‖∑ i ∈ range N, (f i - g i)‖ ≤ 2 * (∑ i ∈ range N, d i).re := by
    rw [Complex.re_sum, mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum (fun i hi => h i (mem_range.mp hi)))
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans_eq ?_
  rw [show (N:ℂ)⁻¹ = ((N:ℝ)⁻¹ : ℝ) by simp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem bad_mean (Q : ℕ) (b : ℕ → Prop) [DecidablePred b] :
    ‖(Q:ℂ)⁻¹ * ∑ x ∈ range Q, (if b x then (1:ℂ) else 0)‖ =
    (((range Q).filter b).card : ℝ) / Q := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, norm_mul, norm_inv,
    Complex.norm_natCast, Complex.norm_natCast, div_eq_inv_mul]

private theorem shift_id (m j U Q W A B : ℕ) (hU : U = Q*W)
    (hb : 0 < B) (hud : U ∣ B) :
    A*(m+B*j)^2/(B*W)%Q = ((A*m^2/B + j*(2*A)*m)%U)/W := by
  have he : A*(m+B*j)^2 = A*m^2 + B*(j*(2*A)*m + B*(A*j^2)) := by ring
  have hd : U ∣ B*(A*j^2) := dvd_mul_of_dvd_left hud _
  rw [he, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb, ← add_assoc,
    ← Nat.mod_mul_right_div_self, Nat.mul_comm W Q, ← hU, Nat.add_mod,
    Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]

theorem joint_linearize (N U W Q A J B G : ℕ) (hU : U = Q*W)
    (hd : U ∣ N) (hn : 0<N) (hu : 0<U) (ha : 0<A) (hj : 0<J) (hb : 0<B)
    (hud : U ∣ B) (hg : 0<G) (hgW : G∣W) (F : ℕ → ℂ) (hf : ∀ m, ‖F m‖ ≤ 1)
    (f : ℕ → ℕ → ℂ) (hff : ∀ m x, ‖f m x‖ ≤ 1)
    (bad : ℕ → ℕ → Prop) [∀ m, DecidablePred (bad m)]
    (E : ℝ) (hbad : ∀ m < N, (((Finset.range Q).filter (bad m)).card:ℝ)/Q ≤ E)
    (eq : ∀ m < N, ∀ j < J, let X := A*(m+B*j)^2/(B*W)%Q; ¬ bad m X → F (m+B*j) = f m X) :
    ‖((N:ℂ)⁻¹ * ∑ m ∈ Finset.range N, F m) -
      (N:ℂ)⁻¹ * (∑ m ∈ Finset.range N, (Q:ℂ)⁻¹ * ∑ x ∈ Finset.range Q, f m x)‖ ≤
      2*(B:ℝ)*J/N + 3*(100/(G:ℝ) + 100*(Q:ℝ)*G*Real.sqrt (1/(J:ℝ)+(2*(A:ℝ))*J/U)) + 2*E := by
  let X := fun m j => A*(m+B*j)^2/(B*W)%Q
  let Err := 100/(G:ℝ) + 100*(Q:ℝ)*G*Real.sqrt (1/(J:ℝ)+(2*(A:ℝ))*J/U)
  let shift := fun g : ℕ → ℕ → ℂ =>
    (N:ℂ)⁻¹ * ∑ m ∈ range N, (J:ℂ)⁻¹ * ∑ j ∈ range J, g m (X m j)
  let uniform := fun g : ℕ → ℕ → ℂ =>
    (N:ℂ)⁻¹ * ∑ m ∈ range N, (Q:ℂ)⁻¹ * ∑ x ∈ range Q, g m x
  let d := fun m x => if bad m x then (1:ℂ) else 0
  let s := (N:ℂ)⁻¹ * ∑ m ∈ range N, (J:ℂ)⁻¹ * ∑ j ∈ range J, F (m+B*j)
  let t := (N:ℂ)⁻¹ * ∑ m ∈ range N, F m
  have lin (g : ℕ → ℕ → ℂ) (h : ∀ m x, ‖g m x‖ ≤ 1) :
      ‖shift g - uniform g‖ ≤ Err := by
    have e := joint_lin N U W Q (2*A) J hU hd hn hu (by positivity) hj
      (fun m => A*m^2/B) g h G hg hgW
    unfold shift uniform X Err
    simp_rw [shift_id _ _ _ _ _ _ _ hU hb hud]
    push_cast at e
    exact e
  have de : ‖uniform d‖ ≤ E := by
    unfold uniform
    apply joint_norm N _ E hn
    intro m hm
    unfold d
    rw [bad_mean]
    exact hbad m hm
  have ed : ‖shift d - uniform d‖ ≤ Err := lin d (by
    intro m x
    unfold d
    split <;> simp)
  have db : (shift d).re ≤ Err + E := by
    refine (Complex.re_le_norm (shift d)).trans ?_
    exact (norm_le_norm_sub_add (shift d) (uniform d)).trans (add_le_add ed de)
  have ss : ‖s - shift f‖ ≤ 2 * (shift d).re := by
    unfold s shift
    apply mean_error
    intro m hm
    apply mean_error
    intro j hj'
    by_cases hh : bad m (X m j)
    · simp only [d, ite_eq_left hh, Complex.one_re]
      exact (norm_sub_le _ _).trans (by linarith [hf (m+B*j), hff m (X m j)])
    · rw [show F (m+B*j) = f m (X m j) from eq m hm j hj' hh]
      simp [d, hh]
  have ts : ‖t - s‖ ≤ 2*(B:ℝ)*J/N := joint_shift N J B hn hj F hf
  change ‖t - uniform f‖ ≤ 2*(B:ℝ)*J/N + 3*Err + 2*E
  linarith [lin f hff, norm_sub_le_norm_sub_add_norm_sub t s (uniform f),
    norm_sub_le_norm_sub_add_norm_sub s (shift f) (uniform f)]

end Smith

