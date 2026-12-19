import TestDualIso45

/-!
# Rounding real numerical classes from above

Very ample classes span the numerical space. Rounding the coefficients up to
integers gives one sequence of line bundles dominating the scaled class on
all curve tests, with convergence against every real linear functional.

Check: `bash work/bridge42/test.sh TestRound45 .3`.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open scoped Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option autoImplicit false

namespace Positive.Active.Deng.SatSingular.Round45
open Surface44

private theorem inv_nat_tendsto_zero :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

/-- Integer ceilings also round negative coefficients from above. -/
theorem tendsto_inv_mul_ceil (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (⌈(n : ℝ) * c⌉ : ℝ)) atTop (𝓝 c) := by
  have hu : Tendsto (fun n : ℕ ↦ c + (n : ℝ)⁻¹) atTop (𝓝 (c + 0)) :=
    tendsto_const_nhds.add inv_nat_tendsto_zero
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    exact (le_inv_mul_iff₀ hn').mpr (Int.le_ceil _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [inv_mul_le_iff₀ hn', mul_add, mul_inv_cancel₀ hn'.ne']
    exact (Int.ceil_lt_add_one _).le

variable {X : Scheme.{0}} (π : X ⟶ Sp ℂ) [IsProjective π]
include π

/-- A common very ample twist expresses each line class as a difference of
very ample classes. Passing to the defining span gives a finite expansion. -/
theorem exists_sum_veryAmple (z : NOne X) :
    ∃ c : {A : X.Line // A.IsVeryAmple π} →₀ ℝ,
      (∑ i ∈ c.support, c i • numClass i.1) = z := by
  let v := fun i : {A : X.Line // A.IsVeryAmple π} ↦ numClass i.1
  let W := Submodule.span ℝ (Set.range v)
  obtain ⟨A, ha⟩ := IsProjective.exists_isVeryAmple π
  have := IsProjective.isProper π
  have h := ample_of_very ha
  have hspan : NOne X ≤ W.map (NOne X).subtype := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨L, rfl⟩
    refine ⟨numClass L, ?_, rfl⟩
    obtain ⟨n, hP, hQ⟩ := ((h.eventually_isVeryAmple_mul L π).and
      (h.eventually_isVeryAmple π)).exists
    rw [← mul_div_cancel_left (A ^ n) L, numClass_div π]
    exact W.sub_mem (Submodule.subset_span ⟨⟨_, hP⟩, rfl⟩)
      (Submodule.subset_span ⟨⟨_, hQ⟩, rfl⟩)
  obtain ⟨w, hw, he⟩ := hspan z.property
  have hz : z ∈ W := (show w = z from Subtype.ext he) ▸ hw
  exact Finsupp.mem_span_range_iff_exists_finsupp.mp hz

private theorem numClass_prod {ι : Type*} (s : Finset ι) (f : ι → X.Line) :
    numClass (∏ i ∈ s, f i) = ∑ i ∈ s, numClass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [numClass_one π]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, numClass_mul π, ih, Finset.sum_insert ha]

/-- One sequence rounds `n • z` upwards on all tests, with sublinear error
against every linear functional. No sign condition on `z` is needed. -/
theorem exists_round_ge (z : NOne X) :
    ∃ L : ℕ → X.Line,
      (∀ (n : ℕ) (t : Numerical.Test X), (n : ℝ) * ev t z ≤ ev t (numClass (L n))) ∧
      (∀ F : NOne X →ₗ[ℝ] ℝ,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * F (numClass (L n))) atTop (𝓝 (F z))) := by
  obtain ⟨c, rfl⟩ := exists_sum_veryAmple π z
  let L : ℕ → X.Line := fun n ↦ ∏ i ∈ c.support, i.1 ^ ⌈(n : ℝ) * c i⌉
  have hL (F : NOne X →ₗ[ℝ] ℝ) (n : ℕ) :
      F (numClass (L n)) = ∑ i ∈ c.support, (⌈(n : ℝ) * c i⌉ : ℝ) * F (numClass i.1) := by
    simp only [L, numClass_prod π, numClass_zpow π, map_sum, map_zsmul, zsmul_eq_mul]
  refine ⟨L, ?_, ?_⟩
  · intro n t
    rw [hL, map_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Int.le_ceil _) (ample_pos π i.property t).le
  · intro F
    simp only [hL, map_sum, map_smul, smul_eq_mul, Finset.mul_sum, ← mul_assoc]
    exact tendsto_finsetSum c.support fun i _ ↦
      (tendsto_inv_mul_ceil (c i)).mul_const (F (numClass i.1))

/-- Multiplication by one fixed very ample bundle makes every test strictly
positive, even at `n = 0`, without changing any of the normalized limits. -/
theorem exists_strict_approx (z : NOne X) (hz : ∀ t : Numerical.Test X, 0 ≤ ev t z) :
    ∃ L : ℕ → X.Line,
      (∀ (n : ℕ) (t : Numerical.Test X), 0 < ev t (numClass (L n))) ∧
      (∀ F : NOne X →ₗ[ℝ] ℝ,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * F (numClass (L n))) atTop (𝓝 (F z))) := by
  obtain ⟨L, hge, hlim⟩ := exists_round_ge π z
  obtain ⟨A, ha⟩ := IsProjective.exists_isVeryAmple π
  refine ⟨fun n ↦ L n * A, ?_, ?_⟩
  · intro n t
    rw [numClass_mul π, map_add]
    exact add_pos_of_nonneg_of_pos ((mul_nonneg (Nat.cast_nonneg n) (hz t)).trans (hge n t))
      (ample_pos π ha t)
  · intro F
    simpa only [numClass_mul π, map_add, mul_add, zero_mul, add_zero] using
      (hlim F).add (inv_nat_tendsto_zero.mul_const (F (numClass A)))

#check exists_round_ge
#check exists_strict_approx
#print axioms exists_sum_veryAmple
#print axioms tendsto_inv_mul_ceil
#print axioms exists_round_ge
#print axioms exists_strict_approx

end Positive.Active.Deng.SatSingular.Round45
end
