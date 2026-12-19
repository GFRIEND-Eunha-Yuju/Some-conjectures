import TestHigher52MixedCut
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big

/-! Uniform cost of stripping hyperplanes; no proportionality of numerical classes. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
namespace Positive.Active.Deng.Higher52
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{0}} {π : X ⟶ Sp ℂ} {d : ℕ} {A H : X.Line}

theorem leading_times {f : ℤ → ℤ} {m : ℤ} (h : Leading d f m) :
    Leading (d+1) (fun t ↦ t * f t) ((d+1 : ℤ)*m) := by
  induction d generalizing f with
  | zero =>
    rw [Leading] at h
    rw [Leading,Leading]
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 h
    filter_upwards [eventually_ge_atTop (N+1)] with t ht
    rw [hN t (by omega),hN (t-1) (by omega)]
    push_cast
    ring
  | succ d ih =>
    have he : ((↑(d+1 : ℕ) : ℤ)+1)*m = (d+1 : ℤ)*m+m := by push_cast; ring
    rw [he]
    refine Leading.succ.mpr (((ih (Leading.succ.mp h)).add (h.shift (-1))).congr (.of_forall fun t ↦ ?_))
    rw [← sub_eq_add_neg]; ring

private def SmoothMono (T : Scheme.{0}) : Prop :=
  ∀ (ρ : T ⟶ Sp ℂ) [IsProjective ρ] [Smooth ρ] (B : T.Line), B.GloballyGenerated →
    ∀ M : T.Line, hd ρ M ≤ hd ρ (M * B)

private theorem hd_mono_smooth [Nonempty X] [IsProjective π] [Smooth π]
    (h : H.GloballyGenerated) (M : X.Line) : hd π M ≤ hd π (M * H) := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  refine clopen_induction (X := X) SmoothMono ?_ ?_ π H h M
  · intro T _ ρ _ _ B hb N
    have := ρ.isIntegral_of_smooth
    exact hd_le_mul ρ hb.eff N
  · intro T Y Z _ _ _ j _ _ i _ _ hc hy hz ρ _ _ B hb N
    have := IsProjective.of_isClosedImmersion j
    have := IsProjective.of_isClosedImmersion i
    rw [hd_split ρ j i hc,hd_split ρ j i hc,map_mul,map_mul]
    exact add_le_add (hy _ _ (hb.pull j) _) (hz _ _ (hb.pull i) _)

theorem strip_bound [IsProjective π] [Nonempty Y] {i : Y ⟶ X}
    [IsClosedImmersion i] [IsProjective (i ≫ π)] [Smooth (i ≫ π)] {s : X.Raw}
    (hc : Cut i H s) (hg : H.GloballyGenerated) (B : X.Line) (k : ℕ) :
    hd π B - hd π (B / H ^ k) ≤ (k : ℤ) * hd (i ≫ π) (i.lineMap B) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hn := hd_mono_smooth (π := i ≫ π) ((hg.pow k).pull i) (i.lineMap (B / H ^ k))
    rw [← map_mul,div_mul_cancel] at hn
    have hh := (hc.restriction π (B / H ^ k)).2.1.trans hn
    rw [pow_succ,← div_div,Nat.cast_succ,add_mul,one_mul]
    omega

/-- At a shifted index the cost is still the *unshifted* number of strips.
The cut may have several connected components. -/
theorem morse_lower_shift [IsIntegral X] [IsProjective π] [Smooth π]
    (hp : Numerical.Pure π (d+1)) (ha : A.IsVeryAmple π) (hh : H.IsVeryAmple π) (c : ℤ) :
    ∀ᶠ t : ℤ in atTop, hd π (A ^ (t+c)) - t *
      (hd π (A ^ (t+c)) - hd π (A ^ (t+c) / H)) ≤ hd π ((A/H) ^ t * A ^ c) := by
  obtain ⟨Y,_,i,_,_,_,_,s,hc⟩ := hyperplane hh hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hc.eventually ha 1)
  filter_upwards [eventually_ge_atTop (N-c),eventually_ge_atTop 0] with t ht ht'
  have he := hN (t+c) (by omega)
  rw [mul_one] at he
  have hs := strip_bound (π := π) hc hh.globallyGenerated (A ^ (t+c)) t.toNat
  rw [← zpow_natCast H,Int.toNat_of_nonneg ht'] at hs
  rw [he,div_zpow,div_mul_eq_mul_div,← zpow_add]
  omega

/-- A section-count lower bound at any fixed twist, with the sharp first-order
coefficient. No pointwise curve hypothesis. -/
theorem morse_eventually [IsIntegral X] [IsProjective π] [Smooth π]
    (hp : Numerical.Pure π (d+1)) (ha : A.IsVeryAmple π) (hh : H.IsVeryAmple π)
    {m n b u : ℤ} {g : ℤ → ℤ}
    (hm : Leading (d+1) (fun t : ℤ ↦ hd π (A ^ t)) m)
    (hn : Leading d (fun t : ℤ ↦ hd π (A ^ t) - hd π (A ^ t / H)) n)
    (hg : Leading (d+1) g u) (hb : 0 ≤ b) (hu : u < b*(m-(d+1 : ℤ)*n)) (L : X.Line) :
    ∀ᶠ t : ℤ in atTop, g t < b * hd π ((A/H) ^ t * L) := by
  have := IsProjective.isProper π
  obtain ⟨k,hk⟩ := ((ample_of_very ha).eventually_isVeryAmple_mul L π).exists
  let c : ℤ := -(k : ℤ)
  have hh' := (((hm.shift c).sub (leading_times (hn.shift c))).mul b).sub hg
  filter_upwards [hh'.eventually_pos (sub_pos.mpr hu),morse_lower_shift hp ha hh c] with t hu' ht
  have hx := hd_le_mul π hk.globallyGenerated.eff ((A/H)^t * A^c)
  rw [mul_assoc,← mul_assoc (A^c),show A^c * A^k = 1 by simp [c],one_mul] at hx
  exact (sub_pos.mp hu').trans_le (mul_le_mul_of_nonneg_left (ht.trans hx) hb)

/-- A strict mixed Hilbert inequality gives bigness, not just rational effectivity. -/
theorem big_div_of_leading [IsIntegral X] [IsProjective π] [Smooth π]
    (hp : Numerical.Pure π (d+1)) (ha : A.IsVeryAmple π) (hh : H.IsVeryAmple π)
    {m n : ℤ} (hm : Leading (d+1) (fun t : ℤ ↦ hd π (A ^ t)) m)
    (hn : Leading d (fun t : ℤ ↦ hd π (A ^ t) - hd π (A ^ t / H)) n)
    (hlt : (d+1 : ℤ)*n < m) : Big (A / H) := by
  have := IsProjective.isProper π
  have ht := morse_eventually hp ha hh hm hn (Leading.zero _) (b := 1) (by decide)
    (by rw [one_mul]; exact sub_pos.mpr hlt) A⁻¹
  obtain ⟨t,hpos,h⟩ := ((eventually_gt_atTop 0).and ht).exists
  rw [one_mul,← div_eq_mul_inv,← eff_iff_hd π] at h
  have hx := (ample_of_very ha).big.mul_eff h
  rw [mul_div_cancel,← Int.toNat_of_nonneg hpos.le,zpow_natCast] at hx
  exact hx.of_pow (by omega)

/-- A mixed Morse estimate in any positive dimension. No conditions on the
    numerical cone, boundary, or chosen components of the hyperplane. -/
theorem big_div_of_more [IsIntegral X] [IsProjective π] [Smooth π]
    (hp : Numerical.Pure π (d+1)) (ha : A.IsVeryAmple π) (hh : H.IsVeryAmple π)
    (hm : More A H (d+1 : ℤ)) : Big (A / H) := by
  obtain ⟨_,_,hlt,h₁,h₂⟩ := mixed_positive hp ha hm
  exact big_div_of_leading hp ha hh h₁ h₂ hlt

theorem qEff_div_of_more [IsIntegral X] [IsProjective π] [Smooth π]
    (hp : Numerical.Pure π (d+1)) (ha : A.IsVeryAmple π) (hh : H.IsVeryAmple π)
    (hm : More A H (d+1 : ℤ)) : QEff (A / H) := (big_div_of_more hp ha hh hm).qEff

#print axioms morse_lower_shift
#print axioms morse_eventually
#print axioms big_div_of_leading
#print axioms big_div_of_more
#print axioms qEff_div_of_more
end Positive.Active.Deng.Higher52
end
