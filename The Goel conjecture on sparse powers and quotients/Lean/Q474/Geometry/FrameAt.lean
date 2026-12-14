import Q474.Geometry.FrameIdeal

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
variable {X : Scheme.{0}} [IsIntegral X] {L M N B C : X.Line} {s t b p q : X.Raw}
    {I J : X.IdealSheafData}

def frameAt (C : X.Line) (ω : X.Fn) (I J : X.IdealSheafData) (x : X) : Prop :=
  ∀ v D : X.Os x, X.toFn x D ≠ 0 → X.toFn x v = C.coeff x * (X.toFn x D * ω) →
    I.stalk x * Ideal.span {D} = J.stalk x * Ideal.span {v}

theorem frameAt_iff (hs : L.Reg s) (ht : M.Reg t) (hb : B.Reg b)
    (hp : N.Reg p) (hq : N.Reg q)
    (tn : X.atGen t ≠ 0) (bn : X.atGen b ≠ 0) (qn : X.atGen q ≠ 0)
    (ω : X.Fn) (hw : ω ≠ 0) (x : X)
    (hi : I.stalk x = Ideal.span {s x * p x})
    (hj : J.stalk x = Ideal.span {b x * t x * q x}) :
    (∃ a : X.Os x, IsUnit a ∧ X.toFn x a =
      (L / (C * B * M)).coeff x *
        (X.atGen s / (ω * X.atGen b * X.atGen t) * X.atGen p / X.atGen q)) ↔
      frameAt C ω I J x := by
  constructor
  · exact fun h v D hd hv => (frame_ideal_iff hs ht hb hp hq tn bn qn ω hw x v D hd hv hi hj).mp h
  · intro h
    obtain ⟨⟨v,D⟩,he⟩ := IsLocalization.surj (nonZeroDivisors (X.Os x)) (C.coeff x * ω)
    have hd : X.toFn x D.val ≠ 0 := (IsLocalization.map_units X.Fn D).ne_zero
    have hv : X.toFn x v = C.coeff x * (X.toFn x D.val * ω) := by
      rw [mul_comm (X.toFn x D.val),← mul_assoc]
      exact he.symm
    exact (frame_ideal_iff hs ht hb hp hq tn bn qn ω hw x v D.val hd hv hi hj).mpr (h _ _ hd hv)

end Q474.Geometry
