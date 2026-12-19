import TestSurfaceDual45
import TestCone45

/-! # Moving-curve duality in dimensions at most two
The curve branch tests the identity immersion; the surface branch uses
intersection with the full real dual of the pseudo-effective cone. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open scoped ENat
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.Deng.SatSingular
open DualCurve45
attribute [local instance] IsProjective.isProper
variable {X : Scheme.{0}} (π : X ⟶ Sp ℂ) [IsProjective π] [Smooth π] [IsIntegral X]
   {S : X.Line}
include π

/-- Moving-curve duality on a smooth integral projective surface. -/
theorem NonpositiveOnMoving.dual_pseudoeffective_surface (hm : NonpositiveOnMoving X S)
    (dim : topologicalKrullDim X = 2) : numClass S⁻¹ ∈ pseudoeffective X := by
  apply mem_of_dual_nonneg π dim
  intro F hF
  rw [← one_div S, numClass_div π, numClass_one π, map_sub, map_zero, sub_nonneg]
  exact hm.surface_dual π dim F hF

/-- An integral curve is its own test outside every proper closed locus. -/
theorem NonpositiveOnMoving.dual_pseudoeffective_curve (hm : NonpositiveOnMoving X S)
    (dim : topologicalKrullDim X = 1) : numClass S⁻¹ ∈ pseudoeffective X := by
  obtain ⟨E,_,⟨x,hx⟩,ht⟩ := hm
  let t : Numerical.Test X := ⟨X,inferInstance,dim,𝟙 X,inferInstance⟩
  have hd := ht t fun h ↦ hx (h ⟨x,rfl⟩)
  change (degree ((𝟙 X : X ⟶ X).lineMap S) : ℝ) ≤ 0 at hd
  rw [Scheme.Hom.id_lineMap] at hd
  have happ := (approximable_dual_iff_degree_nonpos π dim (L := S)).mpr (by exact_mod_cast hd)
  obtain ⟨A,ha⟩ := IsProjective.exists_isVeryAmple π
  apply mem_of_dual_nonneg_of_dim_pos π (by rw [dim]; exact zero_lt_one)
  exact fun F hF ↦ Higgs.approx_nonneg π hF (ample_of_very ha).big happ

omit π [IsProjective π] [Smooth π] [IsIntegral X] in
private theorem succ_le_of_lt {x : WithBot ℕ∞} {k : ℕ} (h : (k : WithBot ℕ∞) < x) :
    ((k+1 : ℕ) : WithBot ℕ∞) ≤ x := by
  obtain ⟨n,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt h)
  have hn : (k : ℕ∞) < n := WithBot.coe_lt_coe.mp (by simpa using h)
  have ht : (k : ℕ∞) + 1 ≤ n := (ENat.add_one_le_iff (by simp : (k : ℕ∞) ≠ ⊤)).mpr hn
  simpa using (WithBot.coe_le_coe.mpr ht : (((k : ℕ∞) + 1) : WithBot ℕ∞) ≤ ↑n)

/-- No dimensional gap, including the case when the test family is empty. -/
theorem NonpositiveOnMoving.dual_pseudoeffective_low (hm : NonpositiveOnMoving X S)
    (hd : topologicalKrullDim X ≤ 2) : numClass S⁻¹ ∈ pseudoeffective X := by
  by_cases hp : 0 < topologicalKrullDim X
  · have h1 : 1 ≤ topologicalKrullDim X := by simpa using succ_le_of_lt (k := 0) (by simpa using hp : ((0:ℕ) : WithBot ℕ∞) < topologicalKrullDim X)
    rcases h1.eq_or_lt with h|h
    · exact hm.dual_pseudoeffective_curve π h.symm
    have h2 : 2 ≤ topologicalKrullDim X := by simpa using succ_le_of_lt (k := 1) (by simpa using h : ((1:ℕ) : WithBot ℕ∞) < topologicalKrullDim X)
    exact hm.dual_pseudoeffective_surface π (le_antisymm hd h2)
  · have hz : numClass S⁻¹ = 0 := by
      apply Subtype.ext
      funext t
      have := t.closed
      exact (hp (lt_of_lt_of_le (by rw [t.dim]; exact zero_lt_one)
        t.i.isClosedEmbedding.isInducing.topologicalKrullDim_le)).elim
    rw [hz]
    simpa only [zero_smul] using mem_of_eff_smul (1 : X.Line) eff_one 0 le_rfl

theorem NonpositiveOnMoving.three_le_of_not_pseudoeffective (hm : NonpositiveOnMoving X S)
    (hn : numClass S⁻¹ ∉ pseudoeffective X) : 3 ≤ topologicalKrullDim X := by
  have h : 2 < topologicalKrullDim X := lt_of_not_ge (fun hd ↦ hn (hm.dual_pseudoeffective_low π hd))
  simpa using succ_le_of_lt (k := 2) (by simpa using h : ((2:ℕ) : WithBot ℕ∞) < topologicalKrullDim X)

#print axioms NonpositiveOnMoving.dual_pseudoeffective_surface
#print axioms NonpositiveOnMoving.dual_pseudoeffective_low
#print axioms NonpositiveOnMoving.three_le_of_not_pseudoeffective
end Positive.Active.Deng.SatSingular
end
