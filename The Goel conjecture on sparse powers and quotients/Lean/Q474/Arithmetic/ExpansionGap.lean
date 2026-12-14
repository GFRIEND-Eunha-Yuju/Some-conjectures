import Q474.Arithmetic.UniformSlope
import Q474.Decision.GraphIsolation

namespace Q474.Arithmetic
open Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Arith
open scoped NumberField Classical

def expansionScale (D k : ℕ) := 16 * D * k

set_option maxHeartbeats 1500000 in
theorem expansion_gap {L : Type} [Field L] [NumberField L]
    (v : FinPlace L) (x : L) (hx : 1 < v.valuation L x)
    (D k l E W C R G m : ℕ) (hD : 0 < D) (hk : Module.finrank ℚ L = k)
    (hm : graphCut (expansionScale D k) l (2 * E) W C (R + G) < m)
    (degree loss cost width H roots scalar : ℝ)
    (hdeg : degree ≤ E) (hcost : cost ≤ R) (hw : width ≤ W)
    (hroots : roots ≤ G) (hh : H ≤ Real.log m + (m : ℝ) * roots)
    (hscalar : scalar ≤ G)
    (hloss : loss ≤ ((l : ℝ) + 1) * (Real.log m + width +
      (1 / (errorDen (expansionScale D k) l G : ℝ)) * H) + C) :
    (D : ℝ) * (loss + cost) + scalar + degree * Real.log m <
      (m : ℝ) * ((Place.fin v).weight * Real.log (v.abv x)) := by
  have hk' : 0 < k := hk ▸ Module.finrank_pos (R := ℚ) (M := L)
  have hs : 0 < expansionScale D k := by unfold expansionScale; positivity
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hdp : (0 : ℝ) < D := by positivity
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.zero_lt_of_lt hm)
  let slope := (Place.fin v).weight * Real.log (v.abv x)
  have hl : 1 ≤ 4 * (k : ℝ) * slope := by
    simpa only [hk,sub_zero,slope] using expanding_scale v x hx 0 (by simp)
  have hslope : 4 ≤ (expansionScale D k : ℝ) * (slope / D) := by
    unfold expansionScale
    push_cast
    rw [← mul_div_assoc,le_div_iff₀ hdp]
    linarith only [mul_le_mul_of_nonneg_left hl hdp.le]
  have hgap := graphCut_gap _ l (2 * E) W C (R + G) G m hs hm (slope / D)
    (2 * (E : ℝ)) loss (cost + (G : ℝ)) width H roots hslope
    (by push_cast; exact le_rfl) (by rw [Nat.cast_add]; exact add_le_add hcost le_rfl)
    hw hroots hh hloss
  rw [← mul_div_assoc,lt_div_iff₀ hdp] at hgap
  have hlog := Real.log_nonneg hm'
  have hsl : 0 < slope := pos_of_mul_pos_right (zero_lt_one.trans_le hl) (by positivity)
  have h1 := (mul_le_mul_of_nonneg_right hdeg hlog).trans
    (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg E) hlog) hd)
  have h2 := hscalar.trans (le_mul_of_one_le_left (Nat.cast_nonneg G) hd)
  change _ < (m : ℝ) * slope
  linarith only [hgap,h1,h2,mul_nonneg (Nat.cast_nonneg m) hsl.le]

end Q474.Arithmetic
