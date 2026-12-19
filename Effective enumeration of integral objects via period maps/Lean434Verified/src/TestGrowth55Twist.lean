import TestGrowth55Model

/-! Choose the two generated lines of a difference and a single controlling
    very ample line for the entire segment. The model correction is absorbed
    in one extra block; no bound on the model itself is needed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical Positive.Active.Deng.Higher52
namespace Positive.Active.Deng.Growth55
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 7000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] IsProjective.isProper
variable {X Y : Scheme.{0}} {P Q U L S : X.Line} {t r N : ℕ}

theorem dominating [IsIntegral X] (π : X ⟶ Sp ℂ) [IsProjective π] (S L : X.Line) :
    ∃ P Q U : X.Line, S = Q / P ∧ P.GloballyGenerated ∧ Q.GloballyGenerated ∧ Big Q ∧
      U.IsVeryAmple π ∧ Eff (U/P) ∧ Eff (U/Q) ∧ Eff (U/L) ∧ Eff (U/(L/S)) := by
  obtain ⟨A,ha⟩ := IsProjective.exists_isVeryAmple π
  have hh := ample_of_very ha
  obtain ⟨m,hq⟩ := (hh.eventually_isVeryAmple_mul S π).exists
  let P := A^m
  let Q := P*S
  have h (B : X.Line) : ∀ᶠ n : ℕ in atTop, Eff (A^n/B) := by
    filter_upwards [hh.eventually_isVeryAmple_mul B⁻¹ π] with n hn
    rw [div_eq_mul_inv]
    exact hn.globallyGenerated.eff
  obtain ⟨n,hn,hp',hq',hl',hs'⟩ := ((eventually_gt_atTop 0).and
    ((h P).and ((h Q).and ((h L).and (h (L/S)))))).exists
  exact ⟨P,Q,A^n,(mul_div_cancel_left P S).symm,ha.globallyGenerated.pow _,
    hq.globallyGenerated,(ample_of_very hq).big,ha.pow hn,hp',hq',hl',hs'⟩

theorem segment_le [IsIntegral X] (hl : Eff (U/L)) (hs : Eff (U/(L/S)))
    {i : ℕ} (hi : i ≤ N) : Eff (U^N / (L^N/S^i)) := by
  have h := (hl.pow (N-i)).mul (hs.pow i)
  convert h using 1
  rw [div_pow,div_pow,div_pow,div_mul_div_comm,← pow_add,Nat.sub_add_cancel hi,
    ← mul_div_assoc,← pow_add,Nat.sub_add_cancel hi]

theorem corrected_le [IsIntegral X] (hu : U.GloballyGenerated) (hl : Eff (U^N/L))
    (hq : Eff (U/Q)) (ht : r ≤ t) : Eff (U^((N+1)*t)/(L^t*Q^r)) := by
  have h := (hl.pow t).mul ((hq.pow r).mul (hu.pow (t-r)).eff)
  rw [div_pow,div_pow,div_mul_eq_mul_div (U^r),← pow_add,Nat.add_sub_of_le ht,
    div_mul_div_comm,← pow_mul,← pow_add] at h
  rwa [add_mul,one_mul]

theorem upstairs_le {f : Y ⟶ X} [IsIntegral Y] [IsDominant f] {B : Y.Line} (hu : U.GloballyGenerated)
    (hl : Eff (U^N/L)) (hq : Eff (U/Q)) (ht : r ≤ t)
    (he : Eff (f.lineMap (L^t*Q^r)/B)) [IsIntegral X] :
    Eff ((f.lineMap U)^((N+1)*t)/B) := by
  have h := ((corrected_le hu hl hq ht).pull f).mul he
  rwa [map_div,map_pow,div_mul_div_cancel] at h

theorem output_eff (f : Y ⟶ X) {B : Y.Line} (he : Eff (f.lineMap (L^t*Q^r)/B)) :
    Eff (f.lineMap ((L/(Q/P))^t) / ((B * (f.lineMap P)^t)/(f.lineMap Q)^(t+r))) := by
  convert he using 1
  rw [map_mul,map_pow,map_pow, map_pow,map_div,map_div,pow_add,div_pow,div_pow]
  rw [div_div_eq_mul_div, div_div_eq_mul_div, div_mul_eq_mul_div]
  rw [mul_div_assoc, mul_div_cancel_left, mul_right_comm, mul_div_mul_right_eq_div]

#print axioms dominating
#print axioms segment_le
#print axioms corrected_le
#print axioms upstairs_le
#print axioms output_eff
end Positive.Active.Deng.Growth55
