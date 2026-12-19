import PositiveBigSep

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 2000000

theorem big_of_ramified_pullback {Y : Scheme.{0}} [IsIntegral Y]
    [CompactSpace Y] [QuasiSeparatedSpace Y] {L : Y.Line} (hL : Big L) (D : Y.Line) :
    ∃ n : ℕ, 0 < n ∧ ∀ {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
      (π : X ⟶ Sp k) [IsProjective π] [IsIntegral X] [Smooth π] [Nontrivial X]
      [CompactSpace X] [QuasiSeparatedSpace X]
      (μ : X ⟶ Y) [IsDominant μ],
      (letI := μ.mapFn.toAlgebra; Algebra.IsAlgebraic Y.Fn X.Fn) →
      ∀ {K B : X.Line} {a : ℝ} {m : ℕ}, Eff B → 0 < a → (n : ℝ) < (m : ℝ) * a →
      numClass K + numClass B - a • numClass (μ.lineMap L) ∈ pseudoeffective X →
      numClass (μ.lineMap D) - (m : ℝ) • numClass B ∈ pseudoeffective X → Big K := by
  obtain ⟨n,⟨_,hb⟩,hn⟩ := ((hL.eventually_eff_big D⁻¹).and
    (Filter.eventually_gt_atTop (0 : ℕ))).exists
  refine ⟨n,hn,?_⟩
  intro k _ _ X π _ _ _ _ _ _ μ _ halg K B a m hB ha hm hlog hram
  have h : Big (L ^ n / D) := by rwa [div_eq_mul_inv]
  have hp := h.pull_algebraic μ halg
  rw [map_div,map_pow] at hp
  exact big_of_boundary_bounds π hp hB ha hm hlog hram

#print axioms big_of_ramified_pullback
end Positive
