import JointStep
import JointIter
import JointNonlinear
import JointStrict

open Finset Filter
namespace Smith
open Decay

theorem joint_bias (D : ℕ) (hD : D = 1 ∨ D = 27) (t : Fin 14 → ℕ)
    (ht : ∀ i, (t i).Prime) (hlt : ∀ i, 5 < t i) (hi : Function.Injective t)
    (a : Fin 14 → ZMod 14) (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ z : ℂ, ‖z‖ = 1 →
      ‖(((10^k:ℕ):ℂ)⁻¹ * ∑ x ∈ Finset.range (10^k),
        ZMod.stdAddChar (∑ i, a i * (S (D*t i^2*x) : ZMod 14)) * z^x)‖ < ε := by
  let c := fun i => D * t i^2
  have hc : ∀ i, 0 < c i := by
    intro i
    have hi' := hlt i
    have : 0 < D := by omega
    unfold c
    positivity
  obtain ⟨b,hb,hu⟩ := joint_nonlin D hD t ht hlt hi a ha
  obtain ⟨δ,hd,hd',gap⟩ := joint_strict (ph a c) (ph a (fun i => c i*b))
    (ph_norm _ _) (ph_norm _ _) b hu
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (univ.sup c) (show (1:ℕ) < 10 by decide)
  have hc' (i : I) : c i < 10^r := lt_of_le_of_lt (le_sup (f := c) (mem_univ i)) hr
  let w := fun i => c i*(b*10^r)+c i
  obtain ⟨L,hl⟩ := pow_unbounded_of_one_lt (univ.sup w + b*10^r + 1) (show (1:ℕ) < 10 by decide)
  have hl' (i : I) : w i < 10^L := by
    have : w i ≤ univ.sup w := le_sup (f := w) (mem_univ i)
    omega
  have hL : 0 < L := by
    by_contra! h
    have : L = 0 := by omega
    rw [this, pow_zero] at hl
    omega
  have hpow : (1:ℝ) ≤ 10^L := one_le_pow₀ (by norm_num)
  have hp : 0 < 1-δ/(10:ℝ)^L := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hp' : 1-δ/(10:ℝ)^L < 1 := sub_lt_self _ (by positivity)
  filter_upwards [joint_iter (B a c) (base a c) L hL _ hp hp'
    (Decay.step a c r L b hb hc' hl' (by omega) δ hd hd' gap) hε] with k hk
  obtain ⟨M,_,hm,h⟩ := hk
  intro z hz
  have H := h (fun _ => 0) hc z hz
  rw [norm_mul, norm_inv]
  simp only [T, ph, c, Nat.add_zero] at H
  push_cast
  simp only [norm_pow, Complex.norm_ofNat]
  apply lt_of_le_of_lt _ hm
  exact (inv_mul_le_iff₀ (by positivity)).mpr H
end Smith

