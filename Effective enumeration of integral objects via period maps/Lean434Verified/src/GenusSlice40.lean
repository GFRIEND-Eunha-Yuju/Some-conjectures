import DengRankClumping

open Filter Topology OAI.NumberTheory.Transcendence.Analytic

namespace Positive.Active.Higgs.Plucker.RankClumping
open PolyDisc GeneralSNC RankMixed Transverse
open private root from DengRankMixed

variable {n : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {T : Fin n → Module.End ℂ B} {A : Finset (Fin n)} {D : ℕ}

/-- On a regular slice, the fractional pole correction dominates the discrepancy between
real character weights and the corresponding integer orders on the cover. -/
theorem slice_decay (c : Orders T A D)
    (ho : ∀ χ ψ : Character T, ∀ i ∈ A,
      weight (χ.val i) < weight (ψ.val i) → c.ord χ i < c.ord ψ i)
    (χ ψ : Character T) {t : Cn n} (ht : t ∈ regularAxes A) {i : Fin n} (hi : i ∈ A) :
    Tendsto (fun z : ℂ ↦
      let w := Function.update t i z
      let y := root A D w
      ‖z‖ ^ (1 - gap (χ.val i) (ψ.val i)) *
        (‖scalar A χ.val (logBranch A w)‖ / ‖monoFactor A (c.ord χ) y‖) *
        (‖monoFactor A (c.ord ψ) y‖ / ‖scalar A ψ.val (logBranch A w)‖))
      (𝓝[≠] 0) (𝓝 0) := by
  let e (j : Fin n) : ℝ := (weight (χ.val j) - (c.ord χ j : ℝ) / D) +
    ((c.ord ψ j : ℝ) / D - weight (ψ.val j))
  let a := 1 - gap (χ.val i) (ψ.val i) + e i
  have hD : (0 : ℝ) < D := Nat.cast_pos.mpr c.pos
  have ha : 0 < a := by
    unfold a e gap
    split_ifs with h
    · have hlt : (c.ord χ i : ℝ) / D < (c.ord ψ i : ℝ) / D :=
        div_lt_div_of_pos_right (Nat.cast_lt.mpr (ho χ ψ i hi h)) hD
      linarith only [hlt]
    · have hlt : (c.ord χ i : ℝ) / D < 1 :=
        (div_lt_one hD).mpr (Nat.cast_lt.mpr (c.small χ i hi))
      have hle : 0 ≤ (c.ord ψ i : ℝ) / D := div_nonneg (Nat.cast_nonneg _) hD.le
      linarith only [hlt, hle]
  have hmono (b : Fin n → ℕ) {w : Cn n} (hw : ∀ j ∈ A, w j ≠ 0) :
      ‖monoFactor A b (root A D w)‖ = ∏ j ∈ A, ‖w j‖ ^ ((b j : ℝ) / D) := by
    rw [monoFactor, norm_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [norm_pow, root, ite_eq_left hj, Complex.norm_exp, Complex.div_natCast_re, Complex.log_re,
      show (b j : ℝ) / D = 1 / (D : ℝ) * b j by ring,
      Real.rpow_mul_natCast (norm_nonneg _), Real.rpow_def_of_pos (norm_pos_iff.mpr (hw j hj)),
      mul_one_div]
  have hprod {w : Cn n} (hw : ∀ j ∈ A, w j ≠ 0) :
      (‖scalar A χ.val (logBranch A w)‖ / ‖monoFactor A (c.ord χ) (root A D w)‖) *
        (‖monoFactor A (c.ord ψ) (root A D w)‖ / ‖scalar A ψ.val (logBranch A w)‖) =
      ∏ j ∈ A, ‖w j‖ ^ e j := by
    rw [scalar_norm χ.val hw, scalar_norm ψ.val hw, hmono _ hw, hmono _ hw, mass, mass,
      ← Finset.prod_div_distrib, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hp := norm_pos_iff.mpr (hw j hj)
    unfold e
    rw [Real.rpow_add hp, Real.rpow_sub hp, Real.rpow_sub hp]
  let K := ∏ j ∈ A.erase i, ‖t j‖ ^ e j
  have hcont : Continuous (fun z : ℂ ↦ ‖z‖ ^ a * K) :=
    ((Real.continuous_rpow_const ha.le).comp continuous_norm).mul continuous_const
  have hlim : Tendsto (fun z : ℂ ↦ ‖z‖ ^ a * K) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero, Real.zero_rpow ha.ne', zero_mul] using hcont.tendsto 0
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne : z ≠ 0 := hz
  have hw : ∀ j ∈ A, Function.update t i z j ≠ 0 := by
    intro j hj
    by_cases he : j = i
    · subst j; rwa [Function.update_self]
    · rw [Function.update_of_ne he]; exact Finset.prod_ne_zero_iff.mp ht j hj
  dsimp only
  rw [mul_assoc, hprod hw, ← Finset.mul_prod_erase A _ hi, Function.update_self,
    ← mul_assoc, ← Real.rpow_add (norm_pos_iff.mpr hne)]
  exact congrArg (‖z‖ ^ a * ·) (Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])

end Positive.Active.Higgs.Plucker.RankClumping
