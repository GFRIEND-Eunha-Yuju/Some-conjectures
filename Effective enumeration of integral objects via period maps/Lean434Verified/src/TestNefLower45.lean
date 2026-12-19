import TestSurfaceRR45
import TestStripCost45
import TestDualIso45

/-!
# A quadratic lower bound for nef lines on a smooth integral projective surface

Twist by a very ample `A` so that `D * A` is very ample too. Removing `A` from
`D ^ n * A ^ (i+1)` costs at most `n (A.D) + (i+1) (A.A)` plus a fixed constant.
The two quadratic contributions cancel exactly against the cross and square terms
in `(D * A)²`. The curves in both Cartier decompositions need only be integral.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

namespace Positive.Active.Deng.SatSingular.NefLower45
open Surface44 DualCurve45
attribute [local instance] IsProjective.isProper

/-- Sum the bounds before removing each copy of the twist, starting at index one. -/
theorem sum_strip_steps (f : ℕ → ℝ) (n : ℕ) {x y k : ℝ}
    (h : ∀ i : ℕ, f (i+1) - f i ≤ (n : ℝ) * x + ((i : ℝ) + 1) * y + k) (m : ℕ) :
    2 * (f m - f 0) ≤ 2 * (m : ℝ) * n * x + (m : ℝ) * (m + 1 : ℝ) * y + 2 * m * k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ]
    linear_combination ih + 2 * h m

variable {X : Scheme.{0}} (π : X ⟶ Sp ℂ) [IsProjective π] [Smooth π] [IsIntegral X]
  (dim : topologicalKrullDim X = 2) {A B D : X.Line}

/-- Match the leading coefficient and the strip fee with the same intersection
pairing, retaining all repeated components in the given order. -/
theorem pair_prod_cuts {ts : List (Numerical.Test X)} {Cs : List X.Line}
    (cuts : List.Forall₂ (fun (t : Numerical.Test X) C ↦ ∃ s, Cut t.i C s) ts Cs)
    (L : X.Line) : pair π dim (numClass Cs.prod) (numClass L) =
      ((ts.map fun t ↦ degree (t.i.lineMap L)).sum : ℝ) := by
  induction cuts with
  | nil => simp [numClass_one π]
  | @cons t C us Ds cut _ ih =>
    obtain ⟨s, hc⟩ := cut
    rw [List.prod_cons, numClass_mul π, map_add, LinearMap.add_apply, pair_cut π dim hc,
      ih, List.map_cons, List.sum_cons, Int.cast_add]
    rfl

/-- Use a genuine line isomorphism for the Hilbert function, not just equality
of numerical classes. -/
theorem very_ample_lower (hB : B.IsVeryAmple π) :
    ∃ c : ℝ, ∀ n : ℕ, pair π dim (numClass B) (numClass B) * (n : ℝ)^2 ≤
      2 * (hd π (B ^ n) : ℝ) + c * ((n : ℝ) + 1) := by
  obtain ⟨ts, Cs, M, b, cuts, he, hb, hu, _⟩ :=
    StripCost45.exists_strip_cost π dim hB.globallyGenerated.eff
  have hr : (B / Cs.prod).Reg b := by rwa [he, mul_div_cancel_left]
  have hp := SurfaceRR45.isomorphic_of_unit hr hu
  obtain ⟨c, h⟩ := SurfaceRR45.quadratic_lower π hB cuts hp
  have hs := pair_prod_cuts π dim cuts B
  rw [numClass_congr π hp] at hs
  refine ⟨c, fun n ↦ ?_⟩
  rw [hs]
  exact_mod_cast h n

/-- The cost constant is chosen for `A` once, independently of all nef `L`. -/
theorem strip_le_pair (hA : Eff A) :
    ∃ k : ℝ, ∀ L : X.Line, (∀ t : Numerical.Test X, 0 ≤ ev t (numClass L)) →
      (hd π L : ℝ) - hd π (L / A) ≤ pair π dim (numClass A) (numClass L) + k := by
  obtain ⟨ts, Cs, M, b, cuts, he, hb, hu, k, _, cost, _⟩ :=
    StripCost45.exists_strip_cost π dim hA
  refine ⟨k, fun L hL ↦ ?_⟩
  have hs := pair_prod_cuts π dim cuts L
  have hclass : numClass A = numClass Cs.prod := by
    rw [he, numClass_mul π, UnitClass45.numClass_eq_zero_of_unit π hb hu, add_zero]
  rw [hclass, hs]
  exact_mod_cast cost L (fun t _ ↦ by
    have ht : (0 : ℝ) ≤ degree (t.i.lineMap L) := hL t
    exact_mod_cast ht)

/-- The total cost for all `n` removals, with the entire term linear in `n`
absorbed in a single constant. -/
theorem twist_cost (hA : A.IsVeryAmple π) (hD : ∀ t : Numerical.Test X, 0 ≤ ev t (numClass D)) :
    ∃ k : ℝ, ∀ n : ℕ, 2 * ((hd π ((D * A) ^ n) : ℝ) - hd π (D ^ n)) ≤
      (2 * pair π dim (numClass A) (numClass D) + pair π dim (numClass A) (numClass A)) *
        (n : ℝ)^2 + k * n := by
  obtain ⟨k, cost⟩ := strip_le_pair π dim hA.globallyGenerated.eff
  have pos (t : Numerical.Test X) : 0 ≤ ev t (numClass A) := by
    have := t.integral
    have := t.closed
    have := IsProjective.of_isClosedImmersion t.i
    change (0 : ℝ) ≤ degree (t.i.lineMap A)
    exact Int.cast_nonneg (degree_pos (t.i ≫ π) t.dim (hA.pull_immersion t.i)).le
  refine ⟨pair π dim (numClass A) (numClass A) + 2 * k, fun n ↦ ?_⟩
  let f (i : ℕ) : ℝ := hd π (D ^ n * A ^ i)
  have step (i : ℕ) : f (i+1) - f i ≤ (n : ℝ) * pair π dim (numClass A) (numClass D) +
      ((i : ℝ) + 1) * pair π dim (numClass A) (numClass A) + k := by
    have h := cost (D ^ n * A ^ (i+1)) (fun t ↦ by
      rw [numClass_mul π, numClass_pow π, numClass_pow π, map_add, map_nsmul, map_nsmul]
      exact add_nonneg (nsmul_nonneg (hD t) n) (nsmul_nonneg (pos t) (i+1)))
    have div : D ^ n * A ^ (i+1) / A = D ^ n * A ^ i := by
      rw [pow_succ, ← mul_assoc, mul_div_cancel_right]
    rw [div, numClass_mul π, numClass_pow π, numClass_pow π, map_add, map_nsmul, map_nsmul,
      nsmul_eq_mul, nsmul_eq_mul, Nat.cast_succ] at h
    exact h
  have total := sum_strip_steps f n step n
  dsimp only [f] at total
  rw [pow_zero, mul_one, ← mul_pow] at total
  linear_combination total

/-- The surface lower bound for any line nonnegative on all integral curve tests.
There is no assumption on effectivity or the sign of its self-intersection. -/
theorem nef_lower (D : X.Line) (hD : ∀ t : Numerical.Test X, 0 ≤ ev t (numClass D)) :
    ∃ c : ℝ, ∀ n : ℕ, pair π dim (numClass D) (numClass D) * (n : ℝ)^2 ≤
      2 * (hd π (D ^ n) : ℝ) + c * ((n : ℝ) + 1) := by
  obtain ⟨H, hH⟩ := IsProjective.exists_isVeryAmple π
  obtain ⟨m, hm, hB⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((ample_of_very hH).eventually_isVeryAmple_mul D π)).exists
  let A := H ^ m
  have hA : A.IsVeryAmple π := hH.pow hm
  rw [mul_comm] at hB
  obtain ⟨b, low⟩ := very_ample_lower π dim (B := D * A) hB
  obtain ⟨k, cost⟩ := twist_cost π dim hA hD
  have square : pair π dim (numClass (D * A)) (numClass (D * A)) =
      pair π dim (numClass D) (numClass D) + 2 * pair π dim (numClass A) (numClass D) +
        pair π dim (numClass A) (numClass A) := by
    simp only [numClass_mul π, map_add, LinearMap.add_apply]
    rw [pair_symm π dim (numClass D) (numClass A)]
    ring
  refine ⟨b + |k|, fun n ↦ ?_⟩
  have hn := low n
  rw [square] at hn
  have hk : k * (n : ℝ) ≤ |k| * ((n : ℝ) + 1) :=
    mul_le_mul (le_abs_self k) (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg n)
      (abs_nonneg k)
  linear_combination hn + cost n + hk

end Positive.Active.Deng.SatSingular.NefLower45
end
