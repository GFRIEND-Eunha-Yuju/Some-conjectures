import TestDualIso45

/-!
# Dual nonnegativity implies pseudo-effectivity for line bundles

A numerical separator forces all the twists `A * L ^ n` to be big. The
normalized classes approach `numClass L` in the topology defining the cone.

Check: `bash work/bridge42/test.sh TestCone45 .3`.
-/

open AlgebraicGeometry CategoryTheory Filter
open scoped Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option autoImplicit false

namespace Positive.Active.Deng.SatSingular.DualCurve45

variable {X : Scheme.{0}}

/-- An effective multiple of each twist puts the corresponding point on the
ray in the closed cone. Only positive `n` are needed for the limit. -/
private theorem mem_of_qEff_twists (π : X ⟶ Sp ℂ) [IsProjective π] {A L : X.Line}
    (h : ∀ n : ℕ, QEff (A * L ^ n)) : numClass L ∈ pseudoeffective X := by
  let : TopologicalSpace (NOne X) := numericalTopology _
  have hc : IsClosed (pseudoeffective X) := isClosed_closure
  have hr : Continuous (fun r : ℝ ↦ r • numClass A + numClass L) := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro F
    change Continuous (fun r : ℝ ↦ F (r • numClass A + numClass L))
    simp only [map_add, map_smul, smul_eq_mul]
    fun_prop
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  suffices (0 : ℝ) • numClass A + numClass L ∈ pseudoeffective X by
    simpa only [zero_smul, zero_add] using this
  apply hc.mem_of_tendsto ((hr.tendsto 0).comp ht)
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (n : ℝ)⁻¹ • numClass A + numClass L ∈ pseudoeffective X
  obtain ⟨m, hm, he⟩ := h n
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hp := mem_of_eff_smul _ he ((n : ℝ)⁻¹ / m) (by positivity)
  rwa [numClass_pow π, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_mul_cancel₀ _ hm',
    numClass_mul π, numClass_pow π, ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul,
    inv_mul_cancel₀ hn', one_smul] at hp

/-- In positive dimension the numerical separator detects every non-big twist. -/
theorem mem_of_dual_nonneg_of_dim_pos (π : X ⟶ Sp ℂ) [IsProjective π] [Smooth π]
    [IsIntegral X] (hd : 0 < topologicalKrullDim X) {L : X.Line}
    (h : ∀ F : NOne X →ₗ[ℝ] ℝ, (∀ z ∈ pseudoeffective X, 0 ≤ F z) → 0 ≤ F (numClass L)) :
    numClass L ∈ pseudoeffective X := by
  have : Nontrivial X := nontrivial_of_dim hd
  obtain ⟨A, ha⟩ := IsProjective.exists_isVeryAmple π
  have bigA : Big A := (ample_of_very ha).big
  have hbig (n : ℕ) : Big (A * L ^ n) := by
    by_contra hn
    obtain ⟨F, hA, hle, hnn⟩ := Numerical.separator π bigA hn
    rw [numClass_mul π, numClass_pow π, map_add, map_nsmul, hA, nsmul_eq_mul] at hle
    exact (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (Nat.cast_nonneg n) (h F hnn))).not_ge hle
  exact mem_of_qEff_twists π (A := A) fun n ↦ (hbig n).qEff

/-- A line class on a smooth integral projective surface belongs to the
pseudo-effective cone if all functionals in the dual cone are nonnegative on it. -/
theorem mem_of_dual_nonneg (π : X ⟶ Sp ℂ) [IsProjective π] [Smooth π] [IsIntegral X]
    (dim : topologicalKrullDim X = 2) {L : X.Line}
    (h : ∀ F : NOne X →ₗ[ℝ] ℝ, (∀ z ∈ pseudoeffective X, 0 ≤ F z) → 0 ≤ F (numClass L)) :
    numClass L ∈ pseudoeffective X :=
  mem_of_dual_nonneg_of_dim_pos π (by rw [dim]; exact zero_lt_two) h

#check mem_of_dual_nonneg
#print axioms mem_of_qEff_twists
#print axioms mem_of_dual_nonneg_of_dim_pos
#print axioms mem_of_dual_nonneg

end Positive.Active.Deng.SatSingular.DualCurve45
