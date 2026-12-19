import TestPower60Moving

/-! # Rechoose the wall after perturbation without losing ampleness

At v ≥ u multiply the old moving divisor by (v-u).den and add an
integral nonnegative multiple of the negative point divisor.  The new
boundary is computed *from the new round-up*, not the old boundary. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {W : ComplexVariety} {P : RationalWeilDivisor W.scheme}
    {K M D B L E : WeilDivisor W.scheme} {u v : ℚ} {m n : ℕ} {hw : W.IsNormal}

/-- A single new denominator and a single integral moving divisor on W. -/
theorem initial_ample (hw : W.IsNormal) (h : Cleared W K M D P u m B L)
    (ha : AmpleMove W (-E)) (he : ∀ F, 0 ≤ E F) (hn : 0 < n) (hs : ∀ F, E F < (n : ℤ)) :
    Cleared W K M D (shiftBy P E (n*m)) u (n*m) (n • B + E) (n • L - E) ∧
      AmpleMove W (n • L - E) := by
  obtain ⟨eq,hi,_,_⟩ := perturb h he hn hs
  have amp : AmpleMove W (n • L - E) := by
    rw [sub_eq_add_neg,add_comm]
    exact ha.add_free hw (h.free.nsmul n)
  exact ⟨⟨Nat.mul_pos hn h.pos,eq,shift_mult h.pos hn h.mult E,amp.free,hi⟩,amp⟩

theorem later_ample (hw : W.IsNormal) (h : Cleared W K M D P u m B L)
    (ha : AmpleMove W L) (hf : FreeDiv W (-M)) (huv : u ≤ v) :
    let r := (v-u).den
    let R := rounded (rationalize W.scheme K - P) M v
    ∃ (q : ℕ) (B' L' : WeilDivisor W.scheme),
      (q : ℚ) = ((r*m : ℕ) : ℚ) * (v-u) ∧ L' = r • L + q • (-M) ∧
      Cleared W K M R P v (r*m) B' L' ∧ AmpleMove W L' := by
  intro r R
  obtain ⟨q,hq⟩ := nat_coeff (sub_nonneg.mpr huv) (show (v-u).den ∣ r*m from dvd_mul_right _ _)
  let L' := r • L + q • (-M)
  have a : AmpleMove W L' := (ha.scale hw r (v-u).den_pos).add_free hw (hf.nsmul q)
  refine ⟨q,(r*m) • (R-K) - L',L',hq,rfl,⟨Nat.mul_pos (v-u).den_pos h.pos,rfl,?_,a.free,
    (sub_add_cancel _ _).symm⟩,a⟩
  ext F
  have he : (L F : ℚ) = (m : ℚ) * (-(P F) - u * (M F : ℚ)) := DFunLike.congr_fun h.mult F
  change (L' F : ℚ) = ((r*m : ℕ) : ℚ) * (-(P F) - v * (M F : ℚ))
  simp only [L',Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,Finsupp.neg_apply]
  push_cast
  rw [he,hq,Nat.cast_mul]
  ring

/-- The moving line in this actual root is ample.  Existence of a different
ample representative would not give this by definitional equality. -/
theorem root_ample (hw : W.IsNormal) [Smooth W.structural] (h : Cleared W K M D P u m B L)
    (ha : AmpleMove W L) : ∃ f g k U A I, Root W D K B L m f g k U A I ∧ A.IsAmple := by
  obtain ⟨g,A,hA,amp,hg⟩ := ha
  obtain ⟨f,hf⟩ := charts_of_equations (smooth_equation W (D-K))
  obtain ⟨U,hU⟩ := hf.model hw
  have hb := (hU.pow hw m).mul (hA.inv hw) hw
  rw [h.integral,add_assoc,add_neg_cancel,add_zero] at hb
  exact ⟨f,g,f^m*g⁻¹,U,A,U^m*A⁻¹,⟨hU,hA,hb,hg,by simp,by simp⟩,amp⟩

#print axioms initial_ample
#print axioms later_ample
#print axioms root_ample
end Q478.Power60
