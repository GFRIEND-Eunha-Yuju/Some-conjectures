import Q474.Geometry.IsomorphicRatio
import Q474.Geometry.OrdinaryVolume

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
variable {X : Scheme.{0}} [IsIntegral X] {L M N B C : X.Line} {s t b p q : X.Raw}

set_option maxHeartbeats 1500000 in
theorem frame_ratio (hs : L.Reg s) (ht : M.Reg t) (hb : B.Reg b)
    (hp : N.Reg p) (hq : N.Reg q)
    (tn : X.atGen t ≠ 0) (bn : X.atGen b ≠ 0) (qn : X.atGen q ≠ 0)
    (ω : X.Fn) (hw : ω ≠ 0) (x : X) (v D : X.Os x)
    (hd : X.toFn x D ≠ 0) (hv : X.toFn x v = C.coeff x * (X.toFn x D * ω)) :
    (∃ a : X.Os x, IsUnit a ∧ X.toFn x a =
      (L / (C * B * M)).coeff x *
        (X.atGen s / (ω * X.atGen b * X.atGen t) * X.atGen p / X.atGen q)) ↔
      Associated (v * b x * t x * q x) (s x * D * p x) := by
  apply unit_fraction_iff (X.toFn x) (X.toFn_injective x)
  · simp only [map_mul,hv,(hb x).toFn,(ht x).toFn,(hq x).toFn]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (C.coeff_ne_zero x) (mul_ne_zero hd hw))
      (mul_ne_zero (B.coeff_ne_zero x) bn)) (mul_ne_zero (M.coeff_ne_zero x) tn))
      (mul_ne_zero (N.coeff_ne_zero x) qn)
  · simp only [map_mul,hv,(hs x).toFn,(ht x).toFn,(hp x).toFn,(hq x).toFn,
      (hb x).toFn,coeff_div,coeff_mul]
    field_simp [C.coeff_ne_zero x,B.coeff_ne_zero x,M.coeff_ne_zero x]
    <;> ring

end Q474.Geometry
