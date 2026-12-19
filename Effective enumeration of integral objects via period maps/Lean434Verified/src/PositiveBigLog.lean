import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions
import Mathlib

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence Filter
namespace Positive
set_option maxHeartbeats 1200000

theorem big_log_of_eff {X Y : Scheme.{0}} [IsIntegral Y] [CompactSpace Y]
    [QuasiSeparatedSpace Y] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    {L D : Y.Line} {m : ℕ} (hm : 0 < m) (hb : Big (L ^ m / D))
    (μ : X ⟶ Y) [IsDominant μ]
    (halg : letI := μ.mapFn.toAlgebra; Algebra.IsAlgebraic Y.Fn X.Fn)
    {K B : X.Line} (hlog : Eff ((K * B) / μ.lineMap L))
    (hram : Eff (μ.lineMap D / B ^ m)) : Big K := by
  have hp := hb.pull_algebraic μ halg
  rw [map_div,map_pow] at hp
  have h := hp.mul_eff hram
  rw [div_mul_div_cancel] at h
  have hk := h.mul_eff (hlog.pow m)
  rw [div_pow,mul_pow,mul_comm,div_mul_div_cancel,mul_div_cancel_right] at hk
  exact (big_pow_iff hm).mp hk

theorem eventually_big_log {Y : Scheme.{0}} [IsIntegral Y] [CompactSpace Y]
    [QuasiSeparatedSpace Y] {L : Y.Line} (hL : Big L) (D : Y.Line) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧ Big (L ^ m / D) ∧
      ∀ {X : Scheme.{0}} [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
        (μ : X ⟶ Y) [IsDominant μ],
        (letI := μ.mapFn.toAlgebra; Algebra.IsAlgebraic Y.Fn X.Fn) →
        ∀ {K B : X.Line}, Eff ((K * B) / μ.lineMap L) →
          Eff (μ.lineMap D / B ^ m) → Big K := by
  filter_upwards [hL.eventually_eff_big D⁻¹, eventually_gt_atTop (0 : ℕ)] with m hb hm
  have h : Big (L ^ m / D) := by rw [div_eq_mul_inv]; exact hb.2
  refine ⟨hm,h,?_⟩
  intro X _ _ _ μ _ halg K B hlog hram
  exact big_log_of_eff hm h μ halg hlog hram

#print axioms big_log_of_eff
#print axioms eventually_big_log
end Positive
