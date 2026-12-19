import MixedPeriod
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-! # Bigness from ratios with different domains of definition

For `s,t` of degree `d` and a fixed nonvanishing `s₀` of degree `e`, use
`s ^ e` and `t * s ^ (e - 1)` against `s₀ ^ d`. Both observations are defined
on the whole chart. Their quotient on `s ≠ 0` recovers `t / s` exactly.
-/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Filter Topology Module

namespace Positive

/-- The two homogeneous observations detect the zero locus and the cross product.
The proof cancels a common factor only off the zero locus. -/
theorem local_ratio_cross {K : Type*} [Field K] {e : ℕ} (he : 0 < e)
    {sy ty by₀ sx tx bx₀ : K} (hy : by₀ ≠ 0) (hx : bx₀ ≠ 0)
    (ha : sy ^ e / by₀ = sx ^ e / bx₀)
    (hb : ty * sy ^ (e - 1) / by₀ = tx * sx ^ (e - 1) / bx₀) :
    (sy = 0 ↔ sx = 0) ∧ ty * sx = tx * sy := by
  have hz : sy = 0 ↔ sx = 0 := by
    simpa only [div_eq_zero_iff, hy, hx, or_false, pow_eq_zero_iff he.ne'] using
      (show sy ^ e / by₀ = 0 ↔ sx ^ e / bx₀ = 0 by rw [ha])
  refine ⟨hz, ?_⟩
  by_cases hs : sx = 0
  · rw [hs, hz.mpr hs, mul_zero, mul_zero]
  have hs' := mt hz.mp hs
  have cancel (s t b : K) (hsb : s ≠ 0) (hb₀ : b ≠ 0) :
      (t * s ^ (e - 1) / b) / (s ^ e / b) = t / s := by
    rw [div_div_div_cancel_right₀ hb₀, ← mul_pow_sub_one he.ne' s,
      mul_div_mul_right _ _ (pow_ne_zero _ hsb)]
  apply (div_eq_div_iff hs' hs).mp
  rw [← cancel sy ty by₀ hs' hy, ← cancel sx tx bx₀ hs hx, ha, hb]

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Different observations may be defined on different open sets. For the orbit
comparison it suffices to know which denominators vanish and to compare ratios
only at the indices where they are defined. The index type may be infinite. -/
theorem big_from_local_ratios {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Sp ℂ) [IsProper π] (L : X.Line)
    (d : I → ℕ) (hd : ∀ i, 0 < d i) (s t : I → X.Raw)
    (hs : ∀ i, (L ^ d i).Reg (s i)) (ht : ∀ i, (L ^ d i).Reg (t i))
    (e : ℕ) (he₀ : 0 < e) (s₀ : X.Raw) (hs₀ : (L ^ e).Reg s₀)
    (u : E → X.pt ℂ) (he : finrank ℂ E = dim X)
    {V : Set E} (ho : IsOpen V) (hn : V.Nonempty)
    (hu : ∀ y ∈ V, π.pt (u y) = Sp.pt (RingHom.id ℂ) ∧ (u y).eval s₀ ≠ 0)
    (ha : ∀ x ∈ V, ∀ i, AnalyticAt ℂ (fun y =>
      (u y).eval (s i) ^ e / (u y).eval s₀ ^ d i) x)
    (hb : ∀ x ∈ V, ∀ i, AnalyticAt ℂ (fun y =>
      (u y).eval (t i) * (u y).eval (s i) ^ (e - 1) / (u y).eval s₀ ^ d i) x)
    {P G : Type} [MetricSpace P] [Group G] [Countable G] [MulAction G P]
    (p : E → P) (hc : ContinuousOn p V)
    (hi : ∀ x ∈ V, ∀ᶠ y in 𝓝 x, p y = p x → y = x)
    (horb : ∀ x ∈ V, ∀ y ∈ V,
      (∀ i, (u y).eval (s i) = 0 ↔ (u x).eval (s i) = 0) →
      (∀ i, (u x).eval (s i) ≠ 0 →
        (u y).eval (t i) / (u y).eval (s i) = (u x).eval (t i) / (u x).eval (s i)) →
      ∃ a : G, a • p x = p y) : Big L := by
  let deg (k : I × Bool) := d k.1 * e
  let den (k : I × Bool) := s₀ ^ d k.1
  let num (k : I × Bool) := if k.2 then t k.1 * s k.1 ^ (e - 1) else s k.1 ^ e
  have hden (k : I × Bool) : (L ^ deg k).Reg (den k) := by
    rw [show deg k = e * d k.1 from Nat.mul_comm _ _, pow_mul]
    exact hs₀.pow _
  have hnum (k : I × Bool) : (L ^ deg k).Reg (num k) := by
    rcases k with ⟨i, b⟩
    change (L ^ (d i * e)).Reg _
    rw [pow_mul]
    cases b
    · exact (hs i).pow e
    · rw [← mul_pow_sub_one he₀.ne' (L ^ d i)]
      exact (ht i).mul ((hs i).pow (e - 1))
  refine big_from_mixed_period_orbits (G := G) π L deg (fun k => Nat.mul_pos (hd k.1) he₀)
    den num hden hnum e he₀ s₀ hs₀ u he ho hn ?_ ?_ p hc hi ?_
  · intro y hy
    refine ⟨(hu y hy).1, (hu y hy).2, fun k => ?_⟩
    rw [show den k = s₀ ^ d k.1 from rfl, map_pow]
    exact pow_ne_zero _ (hu y hy).2
  · rintro x hx ⟨i, b⟩
    cases b
    · simpa only [num, den, Bool.false_eq_true, ite_false, map_pow] using ha x hx i
    · simpa only [num, den, ite_true, map_mul, map_pow] using hb x hx i
  · intro x hx y hy h
    have hpair (i : I) : ((u y).eval (s i) = 0 ↔ (u x).eval (s i) = 0) ∧
        (u y).eval (t i) * (u x).eval (s i) = (u x).eval (t i) * (u y).eval (s i) := by
      apply local_ratio_cross he₀ (pow_ne_zero (d i) (hu y hy).2) (pow_ne_zero (d i) (hu x hx).2)
      · simpa only [num, den, Bool.false_eq_true, ite_false, map_pow] using h (i, false)
      · simpa only [num, den, ite_true, map_mul, map_pow] using h (i, true)
    exact horb x hx y hy (fun i => (hpair i).1) fun i hsi =>
      (div_eq_div_iff (mt (hpair i).1.mp hsi) hsi).mpr (hpair i).2

open OAI.NumberTheory.Transcendence.Analytic

/-- A ratio of sections of the same line is holomorphic wherever its denominator
is nonzero. In a local frame both evaluations are regular functions. -/
theorem holAt_section_ratio {X : Scheme.{0}} {L : X.Line} {x : X.pt ℂ} {s t : X.Raw}
    (hs : L.RegAt x.support s) (ht : L.RegAt x.support t) (hn : x.eval s ≠ 0) :
    HolAt (fun y : X.pt ℂ => y.eval t / y.eval s) x := by
  obtain ⟨w, hw⟩ : ∃ w : X.Rawˣ, L.RegAt x.support w.val := L.exists_frame x.support
  have h (a : X.Raw) (ha : L.RegAt x.support a) :
      HolAt (fun y : X.pt ℂ => y.eval ((w⁻¹).val * a)) x :=
    Scheme.RegAt.holAt_eval (X.regAt_𝒪.mp (hw.frame_iff.mp ha))
  have hn' : x.eval ((w⁻¹).val * s) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero ((w⁻¹).isUnit.map x.eval).ne_zero hn
  apply ((h t ht).div (h s hs) hn').congr
  filter_upwards with y
  rw [map_mul, map_mul, mul_div_mul_left _ _ ((w⁻¹).isUnit.map y.eval).ne_zero]

/-- Geometric version. A holomorphic chart supplies the analyticity of both
observations, and it suffices for the fixed section to be nonzero at one point.
No common nonvanishing locus for the family of denominators is assumed. -/
theorem big_from_local_ratios_of_holOn [NormedSpace ℝ E] [Plots E] [IsHolModel E]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Sp ℂ) [IsProper π] (L : X.Line)
    (d : I → ℕ) (hd : ∀ i, 0 < d i) (s t : I → X.Raw)
    (hs : ∀ i, (L ^ d i).Reg (s i)) (ht : ∀ i, (L ^ d i).Reg (t i))
    (e : ℕ) (he₀ : 0 < e) (s₀ : X.Raw) (hs₀ : (L ^ e).Reg s₀)
    (u : E → X.pt ℂ) (he : finrank ℂ E = dim X)
    {V : Set E} (ho : IsOpen V) (hn : ∃ x ∈ V, (u x).eval s₀ ≠ 0)
    (hu : ∀ y ∈ V, π.pt (u y) = Sp.pt (RingHom.id ℂ)) (hol : HolOn u V)
    {P G : Type} [MetricSpace P] [Group G] [Countable G] [MulAction G P]
    (p : E → P) (hc : ContinuousOn p V)
    (hi : ∀ x ∈ V, ∀ᶠ y in 𝓝 x, p y = p x → y = x)
    (horb : ∀ x ∈ V, ∀ y ∈ V,
      (∀ i, (u y).eval (s i) = 0 ↔ (u x).eval (s i) = 0) →
      (∀ i, (u x).eval (s i) ≠ 0 →
        (u y).eval (t i) / (u y).eval (s i) = (u x).eval (t i) / (u x).eval (s i)) →
      ∃ a : G, a • p x = p y) : Big L := by
  obtain ⟨z, hz, hz₀⟩ := hn
  have hnear : ∀ᶠ y in 𝓝 z, (u y).eval s₀ ≠ 0 := by
    have h := (holAt_section_ratio (hs₀ _) (hs₀ _) hz₀).comp (hol hz)
    filter_upwards [h.continuousAt.eventually_ne (div_ne_zero hz₀ hz₀)] with y hy
    exact fun hzero => hy (by simp [hzero])
  obtain ⟨W, hW, hWo, hzW⟩ := mem_nhds_iff.mp ((ho.eventually_mem hz).and hnear)
  have hWV : W ⊆ V := fun _ hx => (hW hx).1
  have hana (x : E) (hx : x ∈ W) (i : I) (a : X.Raw) (ha : ((L ^ d i) ^ e).Reg a) :
      AnalyticAt ℂ (fun y => (u y).eval a / (u y).eval s₀ ^ d i) x := by
    have hden : ((L ^ d i) ^ e).Reg (s₀ ^ d i) := by
      rw [← pow_mul, Nat.mul_comm (d i) e, pow_mul]
      exact hs₀.pow _
    have hne : (u x).eval (s₀ ^ d i) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ (hW hx).2
    have h := (holAt_section_ratio (hden _) (ha _) hne).comp (hol (hWV hx))
    simpa only [Function.comp_def, map_pow] using h.analyticAt
  refine big_from_local_ratios (G := G) π L d hd s t hs ht e he₀ s₀ hs₀ u he hWo ⟨z, hzW⟩
    (fun y hy => ⟨hu y (hWV hy), (hW hy).2⟩) ?_ ?_ p (hc.mono hWV)
    (fun x hx => hi x (hWV hx)) (fun x hx y hy => horb x (hWV hx) y (hWV hy))
  · intro x hx i
    simpa only [map_pow] using hana x hx i _ ((hs i).pow e)
  · intro x hx i
    have hr : ((L ^ d i) ^ e).Reg (t i * s i ^ (e - 1)) := by
      rw [← mul_pow_sub_one he₀.ne' (L ^ d i)]
      exact (ht i).mul ((hs i).pow _)
    simpa only [map_mul, map_pow] using hana x hx i _ hr

#print axioms local_ratio_cross
#print axioms big_from_local_ratios
#print axioms holAt_section_ratio
#print axioms big_from_local_ratios_of_holOn

end Positive
