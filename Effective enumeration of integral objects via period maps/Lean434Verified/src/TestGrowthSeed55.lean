import TestGrowth55Top

/-! A frequent section bound detects bigness. Conversely a single dilation
of a big line bundle absorbs the prescribed lower-degree cost. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical Positive.Active.Deng.Higher52
namespace Positive.Active.Deng.Growth55
set_option autoImplicit false
attribute [local instance] IsProjective.isProper

/-- Strict lower bound on the factorial-normalized section count infinitely often. -/
def Thick {X : Scheme.{0}} (π : X ⟶ Sp ℂ) (D : ℕ) (L : X.Line) (a : ℤ) : Prop :=
  ∃ᶠ t : ℕ in atTop, a * (t : ℤ)^D < (D.factorial : ℤ) * hd π (L^t)

variable {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp ℂ} {D d : ℕ} {L : X.Line}

/-- A positive integral threshold allows the volume witness `D!`. -/
theorem big_of_thick [IsProjective π] (hp : Volume.dim X = D) {a : ℤ} (ha : 0 < a)
    (h : Thick π D L a) : Big L := by
  refine (Volume.big_iff_volume π L).mpr ⟨D.factorial, ?_⟩
  rw [hp]
  refine Filter.Frequently.mono h fun t ht ↦ ?_
  rw [hd_eq] at ht
  have h₁ : (t : ℤ)^D ≤ a * (t : ℤ)^D :=
    le_mul_of_one_le_left (by positivity) (by omega)
  exact_mod_cast h₁.trans ht.le

/-- The cost has degree at most `d+1`, including when `d = 0`. -/
private theorem seed_gap (d : ℕ) (C H : ℤ) :
    ∀ᶠ n : ℤ in atTop,
      C * (n * ((d+2 : ℤ) * ((d+1 : ℤ) * (n+2)^d + 1) * H + 1)) <
        ((d+2).factorial : ℤ) * n^(d+2) := by
  have hconst : ∃ c, Leading d (fun _ ↦ 1) c := by
    induction d with
    | zero => exact ⟨1, by rw [Leading]; simp⟩
    | succ k ih =>
      obtain ⟨_, h⟩ := ih
      exact ⟨0, leading_raise h⟩
  obtain ⟨_, h₁⟩ := hconst
  have g := (((((leading_pow d).shift 2).mul (d+1 : ℤ)).add h₁).mul (d+2 : ℤ)).mul H
  have low := leading_raise ((leading_times (g.add h₁)).mul C)
  have gap := ((leading_pow (d+2)).mul ((d+2).factorial : ℤ)).sub low
  have hf : 0 < ((d+2).factorial : ℤ) := by exact_mod_cast Nat.factorial_pos _
  filter_upwards [gap.eventually_pos (by rw [sub_zero]; exact mul_pos hf hf)] with n hn
  rw [mul_comm _ H]
  exact sub_pos.mp hn

/-- Pass to the subsequence `N*t` in the full volume bound, not in a frequent bound. -/
private theorem thick_of_gap {C N : ℕ} {a : ℤ} (hN : 0 < N)
    (hC : ∀ᶠ n : ℕ in atTop, n^D ≤ C * Volume.h0 π (L^n))
    (gap : (C : ℤ) * a < (D.factorial : ℤ) * (N : ℤ)^D) :
    Thick π D (L^N) a := by
  have hm : Tendsto (fun t : ℕ ↦ N*t) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ Nat.le_mul_of_pos_left t hN) tendsto_id
  apply Filter.Eventually.frequently
  filter_upwards [eventually_gt_atTop 0, hm.eventually hC] with t ht h
  rw [← pow_mul, hd_eq]
  apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg C)
  rw [← mul_assoc, mul_left_comm (C : ℤ) (D.factorial : ℤ)]
  refine (mul_lt_mul_of_pos_right gap (pow_pos (by exact_mod_cast ht) D)).trans_le ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Int.natCast_nonneg _)

/-- Choose the power before the section exponent. The polynomial comparison itself
works for any integer `H`; nonnegativity makes the prescribed threshold positive. -/
theorem exists_thick_pow (π : X ⟶ Sp ℂ) [IsProjective π] (hp : Volume.dim X = d+2)
    (hL : Big L) (H : ℤ) (_hH : 0 ≤ H) :
    ∃ N : ℕ, 0 < N ∧ Thick π (d+2) (L^N)
      ((N : ℤ) * ((d+2 : ℤ) * ((d+1 : ℤ) * (N+2 : ℤ)^d + 1) * H + 1)) := by
  obtain ⟨C, hC⟩ := Volume.volume_of_big π L hL
  rw [hp] at hC
  have h := tendsto_natCast_atTop_atTop.eventually (seed_gap d C H)
  obtain ⟨N, hN, gap⟩ := ((eventually_gt_atTop (0 : ℕ)).and h).exists
  exact ⟨N, hN, thick_of_gap hN hC gap⟩

end Positive.Active.Deng.Growth55
end
