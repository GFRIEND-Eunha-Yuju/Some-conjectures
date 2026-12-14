import Q474.Geometry.FrameAt

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence LineBundle
namespace Q474.Geometry
variable {X : Scheme.{0}} [IsIntegral X]

theorem frameAt_test (C : X.Line) (ω : X.Fn) (I J : X.IdealSheafData) (x : X)
    (v D : X.Os x) (hd : X.toFn x D ≠ 0)
    (hv : X.toFn x v = C.coeff x * (X.toFn x D * ω)) :
    frameAt C ω I J x ↔ I.stalk x * Ideal.span {D} = J.stalk x * Ideal.span {v} := by
  refine ⟨fun h => h v D hd hv,?_⟩
  intro h v' D' _ hv'
  letI : IsDomain (X.Os x) := (X.toFn_injective x).isDomain (X.toFn x)
  have hn : D ≠ 0 := fun he => hd (by rw [he,map_zero])
  have cross : v * D' = v' * D := by
    apply X.toFn_injective x
    rw [map_mul,map_mul,hv,hv']
    ring
  apply (Ideal.span_singleton_mul_left_inj hn).mp
  rw [mul_right_comm (I.stalk x),h,mul_assoc,Ideal.span_singleton_mul_span_singleton,
    cross,mul_assoc,Ideal.span_singleton_mul_span_singleton]

end Q474.Geometry
