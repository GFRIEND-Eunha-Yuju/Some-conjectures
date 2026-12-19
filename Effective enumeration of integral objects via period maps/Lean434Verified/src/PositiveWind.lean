import OAI.NumberTheory.Transcendence.Geo.Betti.Turn
import Mathlib

open OAI.NumberTheory.Transcendence.Betti
open scoped unitInterval
namespace Positive
set_option maxHeartbeats 700000

theorem wind_mul_pow {x y z : ℂˣ} (q : Path z z) (u : Path y y)
    (p : Path x x) (a : ℕ)
    (he : ∀ t, (q t : ℂ) = (u t : ℂ) * (p t : ℂ) ^ a) :
    wind q = wind u + (a : ℤ) * wind p := by
  have hd : logDelta q = logDelta u + (a : ℂ) * logDelta p := by
    rw [logDelta_eq q (fun t => logAlong u t + (a : ℂ) * logAlong p t) (by fun_prop)]
    · unfold logDelta
      ring
    · intro t
      rw [Complex.exp_add, Complex.exp_nat_mul, ← coe_cexp, ← coe_cexp,
        cexp_logAlong, cexp_logAlong, he t]
  apply wind_eq
  rw [hd,logDelta_wind u,logDelta_wind p,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  ring

theorem wind_unit_pow {T : Type} [TopologicalSpace T] [SimplyConnectedSpace T]
    {b : T} (γ : Path b b) (u : C(T,ℂˣ)) {x z : ℂˣ}
    (q : Path z z) (p : Path x x) (a : ℕ)
    (he : ∀ t, (q t : ℂ) = (u (γ t) : ℂ) * (p t : ℂ) ^ a) :
    wind q = (a : ℤ) * wind p := by
  have hu : wind (γ.map u.continuous) = 0 := by
    have h := (SimplyConnectedSpace.paths_homotopic γ (Path.refl b)).map u
    exact (homotopic_iff_wind.mp h).trans wind_refl
  rw [wind_mul_pow q (γ.map u.continuous) p a he,hu,zero_add]

theorem wind_unit_parameter {T : Type} [TopologicalSpace T] [SimplyConnectedSpace T]
    {b : T} (γ : Path b b) (u : C(T,ℂˣ)) {z : ℂˣ}
    (q : Path z z) (a : ℕ)
    (he : ∀ t, (q t : ℂ) = (u (γ t) : ℂ) * (genLoop t : ℂ) ^ a) :
    wind q = (a : ℤ) := by
  rw [wind_unit_pow γ u q genLoop a he,wind_genLoop,mul_one]

#print axioms wind_mul_pow
#print axioms wind_unit_pow
#print axioms wind_unit_parameter
end Positive
