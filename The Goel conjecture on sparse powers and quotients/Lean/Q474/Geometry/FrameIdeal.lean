import Q474.Geometry.FrameRatio
import Q474.Geometry.IdealRatio

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
variable {X : Scheme.{0}} [IsIntegral X] {L M N B C : X.Line} {s t b p q : X.Raw}
    {I J : X.IdealSheafData}

theorem frame_ideal_iff (hs : L.Reg s) (ht : M.Reg t) (hb : B.Reg b)
    (hp : N.Reg p) (hq : N.Reg q)
    (tn : X.atGen t ≠ 0) (bn : X.atGen b ≠ 0) (qn : X.atGen q ≠ 0)
    (ω : X.Fn) (hw : ω ≠ 0) (x : X) (v D : X.Os x)
    (hd : X.toFn x D ≠ 0) (hv : X.toFn x v = C.coeff x * (X.toFn x D * ω))
    (hi : I.stalk x = Ideal.span {s x * p x})
    (hj : J.stalk x = Ideal.span {b x * t x * q x}) :
    (∃ a : X.Os x, IsUnit a ∧ X.toFn x a =
      (L / (C * B * M)).coeff x *
        (X.atGen s / (ω * X.atGen b * X.atGen t) * X.atGen p / X.atGen q)) ↔
      I.stalk x * Ideal.span {D} = J.stalk x * Ideal.span {v} := by
  rw [frame_ratio hs ht hb hp hq tn bn qn ω hw x v D hd hv, hi, hj,
    Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
    eq_comm, Ideal.span_singleton_eq_span_singleton]
  rw [mul_comm (b x * t x * q x) v,← mul_assoc,← mul_assoc,mul_right_comm (s x)]

end Q474.Geometry
