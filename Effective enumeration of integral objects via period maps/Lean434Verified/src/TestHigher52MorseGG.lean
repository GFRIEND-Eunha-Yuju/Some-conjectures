import TestHigher52CutGrowth

/-! Quantitative algebraic Morse for globally generated lines.  No limit or
positivity on any auxiliary subvariety is assumed. The bound holds on the
entire tail, including all residue classes and any fixed twist. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
namespace Positive.Active.Deng.Higher52
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ} {d : ℕ} {A H : X.Line}

private theorem leading_cancel {f : ℤ → ℤ} {m b : ℤ} (hb : b ≠ 0)
    (h : Leading d (fun t ↦ b*f t) (b*m)) : Leading d f m := by
  induction d generalizing f with
  | zero =>
    rw [Leading] at h ⊢
    filter_upwards [h] with t ht using mul_left_cancel₀ hb ht
  | succ d ih =>
    refine Leading.succ.mpr (ih ?_)
    simpa only [mul_sub] using Leading.succ.mp h

theorem leading_dilate {f : ℤ → ℤ} {m k : ℤ} (h : Leading d f m) (hk : 0 < k) :
    Leading d (fun t ↦ f (k*t)) (m*k^d) := by
  have e := (h.mul (d.factorial:ℤ)).sub ((leading_pow d).mul m)
  rw [mul_comm (d.factorial:ℤ) m,sub_self] at e
  have u := (e.comp_mul_zero hk).add ((leading_pow d).mul (m*k^d))
  rw [zero_add,mul_comm (m*k^d)] at u
  refine leading_cancel (b := (d.factorial:ℤ)) (by exact_mod_cast (Nat.factorial_pos d).ne')
    (u.congr (.of_forall fun t ↦ ?_))
  rw [mul_pow]; ring

private theorem eventually_of_residues {p : ℤ → Prop} {k : ℤ} (hk : 0 < k)
    (h : ∀ r : ℤ, ∀ᶠ t : ℤ in atTop, p (k*t+r)) : ∀ᶠ t : ℤ in atTop, p t := by
  have he : ∀ᶠ t : ℤ in atTop, ∀ r ∈ Set.Ico 0 k, p (k*t+r) :=
    (eventually_all_finite (Set.finite_Ico _ _)).mpr (fun r _ ↦ h r)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop (k*N+k)] with t ht
  have hr : t%k ∈ Set.Ico 0 k := ⟨Int.emod_nonneg _ hk.ne', Int.emod_lt_of_pos _ hk⟩
  have heq := Int.mul_ediv_add_emod t k
  have hq : N ≤ t/k := by
    by_contra! hlt
    have := mul_lt_mul_of_pos_left hlt hk
    have := hr.2
    omega
  simpa only [heq] using hN _ hq (t%k) hr

/-- Full-tail quantitative Morse inequality, with no ampleness condition on the
positive parts. A test polynomial is represented only by its finite difference. -/
theorem morse_generated [IsIntegral X] [IsProjective π] [Smooth π]
    (hp : Numerical.Pure π (d+1)) (ha : A.GloballyGenerated) (hh : H.GloballyGenerated)
    {b u : ℤ} {g : ℤ → ℤ} (hg : Leading (d+1) g u) (hb : 0 ≤ b)
    (hu : u < b*(selfCut π (d+1) A - (d+1 : ℤ)*mixedCut π d A H)) (L : X.Line) :
    ∀ᶠ t : ℤ in atTop, g t < b * hd π ((A/H) ^ t * L) := by
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  obtain ⟨T,ht⟩ := IsProjective.exists_isVeryAmple π
  obtain ⟨k,hk,hgap⟩ := ((eventually_gt_atTop 0).and (morse_gap hp T hu)).exists
  have hva (B : X.Line) (h : B.GloballyGenerated) : (T*B^k).IsVeryAmple π := by
    rw [← Int.toNat_of_nonneg hk.le,zpow_natCast]
    exact ht.mul_globallyGenerated (h.pow _)
  have h₁ := hva A ha
  have h₂ := hva H hh
  apply eventually_of_residues hk
  intro r
  have h := morse_eventually hp h₁ h₂ (selfCut_leading hp h₁) (mixedCut_leading hp h₁ _)
    (leading_dilate (hg.shift r) hk) hb hgap ((A/H)^r * L)
  filter_upwards [h] with t ht'
  rw [zpow_add,mul_assoc]
  rwa [mul_div_mul_left_eq_div,← div_zpow,← zpow_mul] at ht'

/-- The rational polynomial version: for any strict rational lower bound `a/b`
on the mixed difference, `a*t^D < b*D!*h⁰` for all sufficiently large `t`. -/
theorem morse_power [IsIntegral X] [IsProjective π] [Smooth π]
    (hp : Numerical.Pure π (d+1)) (ha : A.GloballyGenerated) (hh : H.GloballyGenerated)
    {a b : ℤ} (hb : 0 < b) (hu : a < b*(selfCut π (d+1) A - (d+1 : ℤ)*mixedCut π d A H))
    (L : X.Line) : ∀ᶠ t : ℤ in atTop, a*t^(d+1) < b*((d+1).factorial:ℤ)*hd π ((A/H)^t*L) := by
  have hf : 0 < ((d+1).factorial:ℤ) := by exact_mod_cast Nat.factorial_pos _
  exact morse_generated hp ha hh ((leading_pow _).mul a) (mul_pos hb hf).le
    (by convert mul_lt_mul_of_pos_right hu hf using 1; ring) L

#print axioms leading_dilate
#print axioms morse_generated
#print axioms morse_power
end Positive.Active.Deng.Higher52
end
