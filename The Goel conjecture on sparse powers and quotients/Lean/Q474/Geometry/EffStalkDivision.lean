import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line

open AlgebraicGeometry OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry
open scoped nonZeroDivisors
namespace Q474.Geometry
variable {X : Scheme.{0}} [IsIntegral X] {L M N : X.Line} {s t F G : X.Raw}

theorem eff_of_stalk_division (hs : L.Reg s) (ht : M.Reg t) (hF : N.Reg F) (hG : N.Reg G)
    (sn : X.atGen s ≠ 0) (tn : X.atGen t ≠ 0) (fnz : X.atGen F ≠ 0) (gn : X.atGen G ≠ 0)
    (h : ∀ x : X, t x * G x ∣ s x * F x) : Eff (L/M) := by
  choose q hq using h
  have he : s * F = (t * G) * q := funext hq
  have hb := ht.mul hG
  have hr : ∀ x : X, (t * G) x ∈ (X.Os x)⁰ := by
    intro x
    letI : IsDomain (X.Os x) := (X.toFn_injective x).isDomain (X.toFn x)
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro hx
    have e := (hb x).toFn
    rw [hx,map_zero,map_mul] at e
    exact (mul_ne_zero ((M*N).coeff_ne_zero x) (mul_ne_zero tn gn)) e.symm
  refine eff_iff_atGen.mpr ⟨q,hb.div (M := L/M) hr ?_,?_⟩
  · rw [mul_right_comm, mul_comm M (L/M), div_mul_cancel, ← he]
    exact hs.mul hF
  · intro hq0
    have e := congrArg X.atGen he
    rw [map_mul,map_mul,hq0,mul_zero] at e
    exact mul_ne_zero sn fnz e

theorem stalk_division_of_ratio (hs : L.Reg s) (ht : M.Reg t) (hF : N.Reg F) (hG : N.Reg G)
    {q : X.Raw} (hq : (L/M).Reg q)
    (he : X.atGen F * X.atGen s = X.atGen q * X.atGen t * X.atGen G) :
    ∀ x : X, t x * G x ∣ s x * F x := by
  have hp := (ht.mul hG).mul hq
  rw [mul_right_comm, mul_comm M (L/M), div_mul_cancel] at hp
  have he' : s * F = t * G * q := (hs.mul hF).eq_of_atGen_eq hp (by
    simp only [map_mul]
    rw [mul_comm (X.atGen s),he]
    ac_rfl)
  exact fun x => ⟨q x,congrFun he' x⟩

end Q474.Geometry
