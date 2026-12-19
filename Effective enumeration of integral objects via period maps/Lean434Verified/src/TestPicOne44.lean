import TestMovingApply
import TestPicOne44Finite

/-!
# Moving tests for Picard number at most one

We use the actual closed integral curves defining `NOne`. A height-one
point in the good open stays of height one in the ambient scheme. Its
reduced closure detects the sign of the very ample ray. In particular no
identity between analytic trace and an algebraic degree is required.

Rebuild in the pinned bridge environment (in order):
`bash work/bridge42/test.sh TestPicOne44Finite .3`
`bash work/bridge42/test.sh TestPicOne44 .3`
-/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open Scheme.IdealSheafData
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Positive.Active.Deng.SatSingular

variable {X : Scheme.{0}}

/-- The reduced closure of a height-one point is a test, with the point
itself in the image. No regularity of this closed curve is required. -/
theorem test_of_height_one (y : X) (hy : Order.height y = 1) :
    ∃ t : Numerical.Test X, y ∈ Set.range t.i := by
  let I := vanishingIdeal (Closeds.closure {y})
  let i := I.subschemeι
  have hi (z : X) : z ∈ Set.range i ↔ z ≤ y := by
    rw [range_subschemeι, coe_support_vanishingIdeal]
    exact specializes_iff_mem_closure.symm
  obtain ⟨η, hη⟩ := (hi y).mpr le_rfl
  have hd : topologicalKrullDim I.subscheme = 1 := by
    rw [Scheme.dim_eq_height (x := η), ← i.height_of_isClosedImmersion, hη, hy]
    · rfl
    · intro z
      rw [← i.le_iff_of_isPreimmersion, hη]
      exact (hi _).mp (Set.mem_range_self _)
  exact ⟨⟨I.subscheme, inferInstance, hd, i, inferInstance⟩, η, hη⟩

/-- Every nonempty open of a positive-dimensional integral variety meets
an actual integral closed curve. The point is chosen *inside* the open,
not by picking an arbitrary specialization of the ambient generic point. -/
theorem exists_test_outside [IsIntegral X] (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π]
    (hd : 0 < topologicalKrullDim X) {E : Set X} (hE : IsClosed E) (hne : Eᶜ.Nonempty) :
    ∃ t : Numerical.Test X, ¬ Set.range t.i ⊆ E := by
  let U : X.Opens := ⟨Eᶜ, hE.isOpen_compl⟩
  obtain ⟨x, hx⟩ := hne
  have hg : (⊤ : X) ⤳ x := Scheme.le_iff_specializes.mp le_top
  let η : U.toScheme := ⟨⊤, hg.mem_open U.isOpen hx⟩
  have hη : 0 < Order.height η := by
    rw [← π.height_eq_of_isOpenImmersion U.ι η]
    rw [Scheme.dim_eq_height (x := (⊤ : X)) (fun _ => le_top)] at hd
    exact WithBot.coe_lt_coe.mp hd
  obtain ⟨u, hu⟩ : ∃ u : U.toScheme, Order.height u = 1 := by
    rcases (Order.one_le_iff_ne_zero.mpr hη.ne').eq_or_lt with he | hl
    · exact ⟨η, he.symm⟩
    · obtain ⟨u, _, hu⟩ := (Order.coe_lt_height_iff (n := 1)
        ((U.ι ≫ π).height_lt_top η)).mp (by simpa using hl)
      exact ⟨u, by simpa using hu⟩
  obtain ⟨t, ht⟩ := test_of_height_one (U.ι u) ((π.height_eq_of_isOpenImmersion U.ι u).trans hu)
  exact ⟨t, fun hs => u.property (hs ht)⟩

/-- Evaluation is strictly positive on a very ample class, even if the
closed test curve is singular. -/
theorem very_ample_test_pos (π : X ⟶ Sp ℂ) [IsProjective π] {A : X.Line}
    (ha : A.IsVeryAmple π) (t : Numerical.Test X) : 0 < (numClass A).val t := by
  have := t.integral
  have := t.closed
  have := IsProjective.of_isClosedImmersion t.i
  change 0 < (degree (t.i.lineMap A) : ℝ)
  exact Int.cast_pos.mpr (degree_pos (t.i ≫ π) t.dim (ha.pull_immersion t.i))

variable [IsIntegral X] (π : X ⟶ Sp ℂ) [Smooth π] [IsProjective π] {S : X.Line}
include π

/-- The moving test alone implies pseudo-effectivity of the dual for
Picard number at most one. The zero-dimensional case needs no curves. -/
theorem NonpositiveOnMoving.dual_pseudoeffective_of_finrank_le_one
    (hm : NonpositiveOnMoving X S) (hρ : finrank ℝ (NOne X) ≤ 1) :
    numClass S⁻¹ ∈ pseudoeffective X := by
  obtain ⟨A, ha⟩ := IsProjective.exists_isVeryAmple π
  by_cases hs : numClass S⁻¹ = 0
  · rw [hs]
    simpa only [zero_smul] using mem_of_eff_smul A ha.globallyGenerated.eff 0 le_rfl
  -- Without positive dimension there are no test curves, so every class is zero.
  have hd : 0 < topologicalKrullDim X := by
    by_contra hn
    apply hs
    apply Subtype.ext
    funext t
    have := t.closed
    exact (hn (lt_of_lt_of_le (by rw [t.dim]; exact zero_lt_one)
      t.i.isClosedEmbedding.isInducing.topologicalKrullDim_le)).elim
  have := IsProjective.isProper π
  obtain ⟨E, hE, hne, htest⟩ := hm
  obtain ⟨t, ht⟩ := exists_test_outside π hd hE hne
  have hp := very_ample_test_pos π ha t
  have hA : numClass A ≠ 0 := by
    intro e
    rw [e] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  -- Only now can the upper bound on `finrank` be used as a dimension bound.
  have : FiniteDimensional ℝ (NOne X) := PicOne44Finite.nOne_finite π
  have : Nontrivial (NOne X) := ⟨_, _, hA⟩
  have hr : finrank ℝ (NOne X) = 1 := le_antisymm hρ finrank_pos
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (numClass A) hA).mp hr (numClass S)
  have hle := htest t ht
  rw [← hc] at hle
  change c * (numClass A).val t ≤ 0 at hle
  have hneg : c ≤ 0 := nonpos_of_mul_nonpos_left hle hp
  rw [← one_div S, numClass_div π, numClass_one π, zero_sub, ← hc, ← neg_smul]
  exact mem_of_eff_smul A ha.globallyGenerated.eff (-c) (neg_nonneg.mpr hneg)

theorem NonpositiveOnMoving.two_le_finrank_of_not_pseudoeffective
    (hm : NonpositiveOnMoving X S) (hn : numClass S⁻¹ ∉ pseudoeffective X) :
    2 ≤ finrank ℝ (NOne X) := by
  exact Nat.le_of_not_lt fun hρ => hn (hm.dual_pseudoeffective_of_finrank_le_one π
    (Nat.le_of_lt_succ hρ))

end Positive.Active.Deng.SatSingular

namespace Positive.Active.SelectedFrame.Restriction
open Analytic.Form Analytic.Kahler Deng.SmoothMetric Deng.SatSingular
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
attribute [local instance] IsProjective.isProper

/-- The same separating data, with the Picard-number bound on `Z`.
Neither the metric test nor the separating functional is weakened. -/
theorem MovingSeparation.ge_two (hs : MovingSeparation) :
    ∃ (Z : SchFT ℂ) (_ : Smooth Z.π) (_ : IsProjective Z.π) (_ : IsIntegral Z.X)
      (S : Z.X.Line) (Φ : NOne Z.X →ₗ[ℝ] ℝ),
      2 ≤ finrank ℝ (NOne Z.X) ∧ NonpositiveOnMoving Z.X S ∧
      (∀ (τ : KForm Z.ratPt) (x : Z.ratPt) (ξ : Form Z.ratPt),
        (frames (Z.holLine cxPt S⁻¹)).HasMetric ξ → 0 ≤ traceDegree τ x ξ) ∧
      (∀ z ∈ pseudoeffective Z.X, 0 ≤ Φ z) ∧ 0 < Φ (numClass S) ∧
      numClass S⁻¹ ∉ pseudoeffective Z.X := by
  obtain ⟨Z, hsm, hp, hi, S, Φ, hm, ht, hΦ, hpos, hn⟩ := hs
  exact ⟨Z, hsm, hp, hi, S, Φ, hm.two_le_finrank_of_not_pseudoeffective Z.π hn,
    hm, ht, hΦ, hpos, hn⟩

#print axioms PicOne44Finite.nOne_finite
#print axioms exists_test_outside
#print axioms NonpositiveOnMoving.dual_pseudoeffective_of_finrank_le_one
#print axioms MovingSeparation.ge_two
end Positive.Active.SelectedFrame.Restriction
end
