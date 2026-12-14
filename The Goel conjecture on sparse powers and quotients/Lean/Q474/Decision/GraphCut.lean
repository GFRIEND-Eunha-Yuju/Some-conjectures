import Q474.Counter.ProjectedGap
import Q474.Decision.FieldScale
import Q474.Decision.RawThreshold

open OAI.NumberTheory.Transcendence.Arith
namespace Q474.Decision.FieldCode

def errorDen (s l G : ℕ) := s * (l + 1) * (G + 1)

def graphCut (s l E W C R : ℕ) :=
  cutoff (s * (E + 4 * (l + 1))) (s * (2 * ((l + 1) * W + C + R)))

theorem errorDen_primrec : Primrec (fun z : ℕ × ℕ × ℕ => errorDen z.1 z.2.1 z.2.2) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp Primrec.fst
    (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
    (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))

theorem graphCut_primrec :
    Primrec (fun z : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      graphCut z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) := by
  have ht : Primrec (fun z : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => z.2.2) := Primrec.snd.comp Primrec.snd
  have hl := Primrec.succ.comp (Primrec.fst.comp Primrec.snd :
    Primrec (fun z : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => z.2.1))
  have hw := Primrec.fst.comp (Primrec.snd.comp ht)
  have hc := Primrec.snd.comp (Primrec.snd.comp ht)
  exact cutoff_primrec.comp (Primrec.nat_mul.comp Primrec.fst
    (Primrec.nat_add.comp (Primrec.fst.comp ht) (Primrec.nat_mul.comp (Primrec.const 4) hl)))
    (Primrec.nat_mul.comp Primrec.fst (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hl hw)
        (Primrec.fst.comp hc)) (Primrec.snd.comp hc))))

theorem errorDen_pos {s : ℕ} (hs : 0 < s) (l G : ℕ) :
    0 < (1 : ℚ) / (errorDen s l G : ℚ) := by
  unfold errorDen
  positivity

set_option maxHeartbeats 800000 in
theorem graphCut_gap (s l E W C R G m : ℕ) (hs : 0 < s) (hm : graphCut s l E W C R < m)
    (slope degree loss cost width H roots : ℝ)
    (hslope : 4 ≤ (s : ℝ) * slope)
    (hdeg : degree ≤ E) (hcost : cost ≤ R) (hw : width ≤ W)
    (hroots : roots ≤ G) (hh : H ≤ Real.log m + (m : ℝ) * roots)
    (hloss : loss ≤ ((l : ℝ) + 1) * (Real.log m + width + (1 / (errorDen s l G : ℝ)) * H) + C) :
    2 * (loss + cost) + degree * Real.log m < (m : ℝ) * slope := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hp : (0 : ℝ) < (errorDen s l G : ℝ) := by unfold errorDen; positivity
  have hunit : (1 : ℝ) / (errorDen s l G : ℝ) ≤ 1 :=
    (div_le_self zero_le_one (by exact_mod_cast (show 1 ≤ errorDen s l G by
      unfold errorDen; exact Nat.succ_le_of_lt (by positivity))))
  have hr : (s : ℝ) * (((l : ℝ) + 1) * (1 / (errorDen s l G : ℝ)) * G) ≤ 1 := by
    rw [one_div, ← mul_assoc, ← mul_assoc, mul_right_comm _ _ (G : ℝ), ← div_eq_mul_inv,
      div_le_one hp]
    unfold errorDen
    push_cast
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
  have hm' : 0 < m := Nat.zero_lt_of_lt hm
  have hlog := Real.log_nonneg (by exact_mod_cast hm' : (1 : ℝ) ≤ m)
  apply Counter.projected_gap slope degree loss cost
    (((l : ℝ) + 1) * (1 / (errorDen s l G : ℝ)) * G) (2 * ((l : ℝ) + 1))
    (((l : ℝ) + 1) * W + C) s _ _ m hm hs'
  · linarith only [hslope,hr]
  · push_cast
    apply mul_le_mul_of_nonneg_left _ hs'.le
    linarith only [hdeg]
  · push_cast
    gcongr
  · have ht := hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left hroots (Nat.cast_nonneg m))
      (Real.log m))
    have hh' := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1 / (errorDen s l G : ℝ) by positivity)
    have hl := mul_le_mul_of_nonneg_right hunit hlog
    have hub : Real.log m + width + 1 / (errorDen s l G : ℝ) * H ≤
        Real.log m + W + (Real.log m + 1 / (errorDen s l G : ℝ) * (m * (G : ℝ))) := by
      linarith only [hw,hh',hl]
    linarith only [hloss,mul_le_mul_of_nonneg_left hub (show 0 ≤ (l : ℝ) + 1 by positivity)]

end Q474.Decision.FieldCode
