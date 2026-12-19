import TestGrowth55Compare
import TestHigher52CutGrowth

/-! A lower bound on the moving top intersection by two successive
    finite-difference comparisons. Neither comparison assumes ampleness of B. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical Positive.Active.Deng.Higher52
namespace Positive.Active.Deng.Growth55
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] IsProjective.isProper
variable {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp ℂ} {D : ℕ}

/-- Extract the leading coefficient of a lower bound without passing to real limits. -/
theorem top_of_lower {g : ℤ → ℤ} {u c : ℤ} (h : Leading D g u)
    (b : ∀ᶠ t : ℤ in atTop, c*t^D ≤ g t) : (D.factorial:ℤ)*c ≤ u := by
  rw [mul_comm, ← sub_nonneg]
  exact (h.sub ((leading_pow D).mul c)).nonneg (b.mono fun _ h' ↦ sub_nonneg.mpr h')

/-- Remove a very ample perturbation *after* dilating, so no fixed auxiliary
    line on the varying model survives in the conclusion. -/
theorem selfCut_of_growth [IsProjective π] [Smooth π] (hp : Numerical.Pure π D)
    {B : X.Line} (hb : B.GloballyGenerated) {c : ℤ}
    (b : ∀ k : ℤ, 0 < k → c*k^D ≤ hd π (B^k)) :
    (D.factorial:ℤ)*c ≤ selfCut π D B := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  obtain ⟨T, ht⟩ := IsProjective.exists_isVeryAmple π
  have hf : 0 < (D.factorial:ℤ) := by exact_mod_cast Nat.factorial_pos _
  apply le_of_mul_le_mul_left _ hf
  apply top_of_lower (leading_selfCut hp T B)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (T * B^n).IsVeryAmple π := by
    rw [← Int.toNat_of_nonneg hn.le, zpow_natCast]
    exact ht.mul_globallyGenerated (hb.pow _)
  rw [mul_assoc]
  apply top_of_lower (selfCut_leading hp hn')
  filter_upwards [eventually_gt_atTop 0] with t tt
  have hT : Eff (T^t) := by
    rw [← Int.toNat_of_nonneg tt.le, zpow_natCast]
    exact (ht.globallyGenerated.pow _).eff
  rw [mul_assoc, ← mul_pow, mul_zpow, mul_comm (T^t), ← zpow_mul]
  exact (b (n*t) (mul_pos hn tt)).trans (hd_le_mul π hT _)

/-- One exponent, chosen on X before any model or moving part, suffices. -/
theorem uniform_top (π : X ⟶ Sp ℂ) [IsProjective π] {A : X.Line}
    (ha : Big A) (ga : A.GloballyGenerated) :
    ∃ r : ℕ, 0 < r ∧ ∀ {Y : Scheme.{0}} [IsIntegral Y] (f : Y ⟶ X)
      [IsProjective (f ≫ π)] [Smooth (f ≫ π)], Birat f → Numerical.Pure (f ≫ π) (Volume.dim X) →
      ∀ M : Y.Line, M.GloballyGenerated →
        ((Volume.dim X).factorial:ℤ)*hd (f ≫ π) M ≤
          selfCut (f ≫ π) (Volume.dim X) (M * f.lineMap (A^r)) := by
  obtain ⟨r,hr,h⟩ := uniform_hd π ha
  refine ⟨r,hr,?_⟩
  intro Y hy f py sy hf hp M hm
  have := IsProper.of_comp f π
  exact selfCut_of_growth hp (hm.mul ((ga.pow r).pull f)) (h f hf M)

#print axioms top_of_lower
#print axioms selfCut_of_growth
#print axioms uniform_top
end Positive.Active.Deng.Growth55
