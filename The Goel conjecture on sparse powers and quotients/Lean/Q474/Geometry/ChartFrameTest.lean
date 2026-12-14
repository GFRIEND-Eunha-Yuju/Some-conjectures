import Q474.Geometry.FrameAtTest
import Q474.Geometry.AffineIdealEquation

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
    {π : X ⟶ Sp K} {n : ℕ} (h : SmoothN π n)

theorem chart_frame_test (w : Fin n → X.Fn) (I J : X.IdealSheafData) (x : X)
    (z : Fin n → X.Os x) (hz : π.Chart x z) (d : X.Os x)
    (A : Matrix (Fin n) (Fin n) (X.Os x)) (hd : X.toFn x d ≠ 0) :
    letI := π.spFn.toAlgebra
    (∀ j, X.toFn x d • KaehlerDifferential.D K X.Fn (X.toFn x (z j)) =
      ∑ i, X.toFn x (A i j) • dlog K (w i)) →
    (frameAt (canonical π) (genericVolumeFrame h w) I J x ↔
      I.stalk x * Ideal.span {A.det} = J.stalk x * Ideal.span {d ^ n}) := by
  let _ := π.spFn.toAlgebra
  intro he
  have hv := ordinary_volume_change h x z d A w he
  have hu := h.volume_chart hz
  have hn : X.toFn x A.det ≠ 0 := by
    intro h0
    rw [h0,zero_mul,mul_zero,map_mul,map_pow] at hv
    exact mul_ne_zero (hu.map (X.toFn x)).ne_zero (pow_ne_zero _ hd) hv
  rw [frameAt_test _ _ _ _ _ _ _ hn hv,
    mul_comm (h.volume x z) (d ^ n), Ideal.span_singleton_eq_span_singleton.mpr (associated_mul_unit_left _ _ hu)]

end Q474.Geometry
