import DengRankClumping

/-! # Separating an untwisted step by a single family of upstairs rows

The two changes of gauge do not in general preserve limit spans. Compare
individual homogeneous rows *before* taking any limit. This retains the
full character of the input column, including irrational residues.
-/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
namespace Higgs.Plucker.RankClumping
open Unipotent GeneralSNC RankDisk RankCross Transverse BaseGauge
open RankMixed (monoFactor cover)
attribute [local instance] charsFintype
variable {n d D : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [FiniteDimensional ℂ B] {T : Fin n → Module.End ℂ B} {A : Finset (Fin n)}
  (hc : ∀ i j, Commute (T i) (T j)) (c : Orders T A D)
  (ψ : Fin d → Character T) (ℓ : ∀ j, block T (ψ j) →ₗ[ℂ] ℂ)
  {t y : Cn n} {ρ C : ℝ}

/-- Transfer an inverse estimate to the logarithmic gauge. For a normalized
column we keep the exact ratio for its readout character, not the largest
pole over all characters. -/
theorem transfer_inverse {U E : Submodule ℂ B} (hy : y ∈ sncBox A ρ)
    (he : ∀ v ∈ U, ∃ w ∈ E, ∀ χ : Character T,
      component hc χ v = scalar A χ.val (logBranch A t) • component hc χ w)
    (hC : 0 < C) (hb : ∀ u ∈ E.map (diagonal hc c y), ‖u‖ ≤ C * ‖blockReadout hc ψ ℓ u‖) :
    (∀ v ∈ U, blockReadout hc ψ ℓ v = 0 → v = 0) ∧
    ∀ (j : Fin d) (χ : Character T), ∀ v ∈ U,
      blockReadout hc ψ ℓ v = Pi.basisFun ℂ (Fin d) j →
      ‖component hc χ v‖ ≤ (‖scalar A χ.val (logBranch A t)‖ / ‖monoFactor A (c.ord χ) y‖) *
        (‖monoFactor A (c.ord (ψ j)) y‖ / ‖scalar A (ψ j).val (logBranch A t)‖) *
          (‖component hc χ‖ * C) := by
  let R := blockReadout hc ψ ℓ
  let b := fun χ : Character T ↦ monoFactor A (c.ord χ) y
  let s := fun χ : Character T ↦ scalar A χ.val (logBranch A t)
  have hbn (χ) : b χ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦ pow_ne_zero _ ((hy i).2 hi)
  have hsn (χ) : s χ ≠ 0 := scalar_ne _ _ _
  have row (v w : B) (hw : ∀ χ, component hc χ v = s χ • component hc χ w) (k : Fin d) :
      R (diagonal hc c y w) k = (b (ψ k) / s (ψ k)) * R v k := by
    change ℓ k (component hc (ψ k) _) = _ * ℓ k (component hc (ψ k) _)
    rw [component_diagonal, hw, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, div_mul_cancel₀ _ (hsn _)]
  constructor
  · intro v hv hz
    obtain ⟨w,hw,heq⟩ := he v hv
    have hz' : R (diagonal hc c y w) = 0 := funext fun k ↦ by
      rw [row v w heq,show R v = 0 from hz,Pi.zero_apply,mul_zero]
    have hu := hb _ ⟨w,hw,rfl⟩
    rw [show blockReadout hc ψ ℓ _ = 0 from hz',norm_zero,mul_zero] at hu
    have hw0 : w = 0 := (diagonal_injective hc c hy) ((norm_le_zero_iff.mp hu).trans (map_zero _).symm)
    apply (assemble hc).symm.injective
    funext χ
    change component hc χ v = component hc χ 0
    rw [heq,hw0,map_zero,smul_zero]
  intro j χ v hv hj
  obtain ⟨w,hw,heq⟩ := he v hv
  have hr : ‖R (diagonal hc c y w)‖ ≤ ‖b (ψ j)‖ / ‖s (ψ j)‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
    rw [row v w heq,show R v = _ from hj,Pi.basisFun_apply,Pi.single_apply]
    split_ifs with hk
    · subst k; rw [mul_one,norm_div]
    · rw [mul_zero,norm_zero]; positivity
  have hu := (hb _ ⟨w,hw,rfl⟩).trans (mul_le_mul_of_nonneg_left hr hC.le)
  have hm := (component hc χ).le_opNorm (diagonal hc c y w)
  rw [component_diagonal,norm_smul] at hm
  have hdiv : ‖component hc χ w‖ ≤ (‖component hc χ‖ * (C * (‖b (ψ j)‖ / ‖s (ψ j)‖))) / ‖b χ‖ := by
    rw [le_div_iff₀ (norm_pos_iff.mpr (hbn χ)),mul_comm]
    exact hm.trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  rw [heq,norm_smul]
  refine (mul_le_mul_of_nonneg_left hdiv (norm_nonneg _)).trans_eq ?_
  change ‖s χ‖ * _ = (‖s χ‖ / ‖b χ‖) * (‖b (ψ j)‖ / ‖s (ψ j)‖) * _
  ring

#print axioms transfer_inverse
end Higgs.Plucker.RankClumping
end Positive.Active
end
