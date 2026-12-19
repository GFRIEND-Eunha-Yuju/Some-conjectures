import TestSurface44

/-! Successive Cartier cuts of a very ample line. The ordered lists retain
multiplicities; no test curve is assumed smooth, nor is the whole section
assumed reduced. All differences and all error terms are integral. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace Positive.Active.Deng.SatSingular.SurfaceRR45
attribute [local instance] IsProjective.isProper

variable {X : Scheme.{0}} (π : X ⟶ Sp ℂ) [IsProjective π]
  {B : X.Line} {ts : List (Numerical.Test X)} {Cs : List X.Line}

/-- At the head, restrict before removing its factor. The remaining twist
is the product of the tail. All uses below pair the two lists by `Forall₂`. -/
def sliceSum (M : X.Line) : List (Numerical.Test X) → List X.Line → ℤ
  | t :: us, C :: Ds =>
    hd (t.i ≫ π) (t.i.lineMap (M * (C * Ds.prod))) + sliceSum M us Ds
  | _, _ => 0

/-- The exact cumulative restriction identity, before identifying the product
with the very ample line. Every occurrence contributes its own restriction. -/
theorem eventually_slices (hB : B.IsVeryAmple π)
    (cuts : List.Forall₂ (fun (t : Numerical.Test X) C ↦ ∃ s, Cut t.i C s) ts Cs) :
    ∀ᶠ n : ℤ in atTop, hd π (B ^ n * Cs.prod) - hd π (B ^ n) =
      sliceSum π (B ^ n) ts Cs := by
  induction cuts with
  | nil => exact Eventually.of_forall fun n ↦ by simp [sliceSum]
  | @cons t C us Ds cut _ ih =>
    obtain ⟨s, hc⟩ := cut
    have := t.closed
    filter_upwards [hc.eventually hB (Ds.prod * C), ih] with n hcut htail
    rw [← mul_assoc, mul_div_cancel_right, mul_assoc, mul_comm Ds.prod C] at hcut
    rw [List.prod_cons, sliceSum, ← hcut, ← htail, sub_add_sub_cancel]

/-- The first difference of a single summand is independent of its fixed
suffix twist `M`. Only integrality and dimension one of the test are used. -/
theorem eventually_curve_step (hB : B.IsVeryAmple π) (t : Numerical.Test X) (M : X.Line) :
    ∀ᶠ n : ℤ in atTop,
      hd (t.i ≫ π) (t.i.lineMap (B ^ (n+1) * M)) -
        hd (t.i ≫ π) (t.i.lineMap (B ^ n * M)) = degree (t.i.lineMap B) := by
  have := t.integral
  have := t.closed
  have := IsProjective.of_isClosedImmersion t.i
  have : IsProjective (t.i ≫ π) := IsProjective.comp ..
  filter_upwards [eventually_degree (t.i ≫ π) t.dim (hB.pull_immersion t.i)
    (t.i.lineMap M) (t.i.lineMap B)] with n hn
  rw [zpow_add, zpow_one, mul_right_comm (B ^ n) B M]
  simp only [map_mul, map_zpow]
  exact hn

/-- Subtract two successive lists of slices, term by term. -/
theorem eventually_slice_step (hB : B.IsVeryAmple π)
    (cuts : List.Forall₂ (fun (t : Numerical.Test X) C ↦ ∃ s, Cut t.i C s) ts Cs) :
    ∀ᶠ n : ℤ in atTop, sliceSum π (B ^ (n+1)) ts Cs - sliceSum π (B ^ n) ts Cs =
      (ts.map fun t ↦ degree (t.i.lineMap B)).sum := by
  induction cuts with
  | nil => exact Eventually.of_forall fun n ↦ by simp [sliceSum]
  | @cons t C us Ds _ _ ih =>
    filter_upwards [eventually_curve_step π hB t (C * Ds.prod), ih] with n hhead htail
    rw [sliceSum, sliceSum, add_sub_add_comm, hhead, htail, List.map_cons, List.sum_cons]

/-- A genuine isomorphism of the product, rather than numerical equivalence,
identifies the telescoping difference with the Hilbert first difference. -/
theorem eventually_first_difference (hB : B.IsVeryAmple π)
    (cuts : List.Forall₂ (fun (t : Numerical.Test X) C ↦ ∃ s, Cut t.i C s) ts Cs)
    (hp : Cs.prod.Isomorphic B) :
    ∀ᶠ n : ℤ in atTop, hd π (B ^ (n+1)) - hd π (B ^ n) = sliceSum π (B ^ n) ts Cs := by
  filter_upwards [eventually_slices π hB cuts] with n hn
  rw [zpow_add, zpow_one, ← hd_congr π (.mul (.refl (B ^ n)) hp)]
  exact hn

/-- The forward second difference equals the sum of degrees, with repetitions. -/
theorem eventually_second_difference (hB : B.IsVeryAmple π)
    (cuts : List.Forall₂ (fun (t : Numerical.Test X) C ↦ ∃ s, Cut t.i C s) ts Cs)
    (hp : Cs.prod.Isomorphic B) :
    ∀ᶠ n : ℤ in atTop, hd π (B ^ (n+2)) - hd π (B ^ (n+1)) -
      (hd π (B ^ (n+1)) - hd π (B ^ n)) = (ts.map fun t ↦ degree (t.i.lineMap B)).sum := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (eventually_first_difference π hB cuts hp)
  filter_upwards [eventually_ge_atTop m, eventually_slice_step π hB cuts] with n hn hdif
  rw [show n + 2 = n + 1 + 1 by omega, hm (n+1) (by omega), hm n hn]
  exact hdif

/-- The same coefficient in the backward-difference convention of `Numerical`. -/
theorem leading_two (hB : B.IsVeryAmple π)
    (cuts : List.Forall₂ (fun (t : Numerical.Test X) C ↦ ∃ s, Cut t.i C s) ts Cs)
    (hp : Cs.prod.Isomorphic B) :
    Leading 2 (fun n ↦ hd π (B ^ n)) (ts.map fun t ↦ degree (t.i.lineMap B)).sum := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (eventually_second_difference π hB cuts hp)
  rw [Leading, Leading, Leading]
  filter_upwards [eventually_ge_atTop (m+2)] with n hn
  have e := hm (n-1-1) (by omega)
  rwa [show n-1-1+2 = n by omega, sub_add_cancel] at e

/-- Once the second difference is `d`, the increments of the error
`d*n² - 2*f(n)` are constant. A bound over the finite prefix therefore
bounds *all* increments, including those before the first exact slice. -/
theorem quadratic_lower_of_second_difference {f : ℕ → ℤ} {d : ℤ}
    (h : ∀ᶠ n : ℕ in atTop, f (n+2) - f (n+1) - (f (n+1) - f n) = d) :
    ∃ c : ℤ, ∀ n : ℕ, d * (n : ℤ)^2 ≤ 2 * f n + c * ((n : ℤ) + 1) := by
  let g (n : ℕ) := d * (n : ℤ)^2 - 2 * f n
  let δ (n : ℕ) := g (n+1) - g n
  have hδ : ∀ᶠ n : ℕ in atTop, δ (n+1) = δ n := by
    filter_upwards [h] with n hn
    dsimp only [δ, g]
    push_cast
    linear_combination -2 * hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp hδ
  obtain ⟨K, hK⟩ := ((Set.finite_Iic N).image δ).bddAbove
  have bound (n : ℕ) : δ n ≤ K := by
    induction n with
    | zero => exact hK ⟨0, Nat.zero_le _, rfl⟩
    | succ n ih =>
      by_cases hn : N ≤ n
      · exact (hN n hn).le.trans ih
      · exact hK ⟨n+1, show n+1 ≤ N by omega, rfl⟩
  let c := max K (g 0)
  refine ⟨c, fun n ↦ sub_le_iff_le_add'.mp ?_⟩
  change g n ≤ c * ((n : ℤ) + 1)
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_add, mul_one] using le_max_right K (g 0)
  | succ n ih =>
    have step : g (n+1) - g n ≤ c := (bound n).trans (le_max_left _ _)
    rw [Nat.cast_succ, mul_add c ((n : ℤ) + 1), mul_one]
    exact (sub_le_iff_le_add'.mp step).trans (add_le_add ih le_rfl)

/-- A uniform integral quadratic lower estimate for **all** natural twists.
The Cartier presentation already supplies the geometric inputs; no extra
smoothness or dimension hypothesis on the ambient scheme is needed. -/
theorem quadratic_lower (hB : B.IsVeryAmple π)
    (cuts : List.Forall₂ (fun (t : Numerical.Test X) C ↦ ∃ s, Cut t.i C s) ts Cs)
    (hp : Cs.prod.Isomorphic B) :
    ∃ c : ℤ, ∀ n : ℕ, (ts.map fun t ↦ degree (t.i.lineMap B)).sum * (n : ℤ)^2 ≤
      2 * hd π (B ^ n) + c * ((n : ℤ) + 1) := by
  apply quadratic_lower_of_second_difference (f := fun n ↦ hd π (B ^ n))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_second_difference π hB cuts hp)] with n hn
  rw [show (n : ℤ) + 2 = ((n+2 : ℕ) : ℤ) by omega,
      show (n : ℤ) + 1 = ((n+1 : ℕ) : ℤ) by omega,
      zpow_natCast, zpow_natCast, zpow_natCast] at hn
  exact hn

/-- An actual everywhere-unit regular section of the quotient supplies the
isomorphism. A generically nonzero section would not suffice. -/
theorem isomorphic_of_unit {L M : X.Line} {u : X.Raw}
    (hr : (M / L).Reg u) (hu : ∀ x, IsUnit (u x)) : L.Isomorphic M := by
  obtain ⟨v, rfl⟩ := Pi.isUnit_iff.mpr hu
  exact ⟨v, LineBundle.principal_mul_eq_iff.mpr hr⟩

/-- Direct interface for explicitly indexed cut lines and sections. -/
theorem quadratic_lower_indexed (hB : B.IsVeryAmple π) (ts : List (Numerical.Test X))
    (C : Fin ts.length → X.Line) (s : Fin ts.length → X.Raw)
    (cuts : ∀ i, Cut (ts.get i).i (C i) (s i)) (hp : (∏ i, C i) = B) :
    ∃ c : ℤ, ∀ n : ℕ, (ts.map fun t ↦ degree (t.i.lineMap B)).sum * (n : ℤ)^2 ≤
      2 * hd π (B ^ n) + c * ((n : ℤ) + 1) := by
  refine quadratic_lower π hB (Cs := List.ofFn C) ?_ ?_
  · apply List.forall₂_of_length_eq_of_get List.length_ofFn.symm
    intro i hi hj
    rw [List.get_ofFn]
    exact ⟨s ⟨i, hi⟩, cuts ⟨i, hi⟩⟩
  · rw [List.prod_ofFn, hp]

end Positive.Active.Deng.SatSingular.SurfaceRR45
end
