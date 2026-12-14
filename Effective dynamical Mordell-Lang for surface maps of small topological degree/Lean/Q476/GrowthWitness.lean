import Mathlib
import Q476.GrowthAbsolute
import Q476.GeomPointwise

/-! The finite polynomial witnesses of Section 2 on projective points. -/

namespace Q476.Growth

open GeomPointwise

variable {K J : Type*} [Field K] [NumberField K] [Fintype J]

theorem absolute_triple {P Q R : Projectivization K (J → K)}
    {p q r : J → K} {b m : ℕ} {A : ℝ}
    (hm : 0 < m) (hA : 1 ≤ A) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (w : Witness ![p,r] q ![b,1] m (4*b+2) A)
    (hP : P = Projectivization.mk K p hp)
    (hQ : Q = Projectivization.mk K q hq)
    (hR : R = Projectivization.mk K r hr) :
    (4 * (b : ℝ) + 2) * absoluteHeight Q ≤
      b * absoluteHeight P + absoluteHeight R + Real.log A / m := by
  rw [hP, hQ, hR, absoluteHeight_mk hp, absoluteHeight_mk hq, absoluteHeight_mk hr]
  exact GeomPointwise.triple hm hA hp hq hr w

theorem absolute_pair {P Q : Projectivization K (J → K)}
    {p q : J → K} {B m : ℕ} {A : ℝ}
    (hm : 0 < m) (hA : 1 ≤ A) (hp : p ≠ 0) (hq : q ≠ 0)
    (w : Witness ![p] q ![B] m 1 A)
    (hP : P = Projectivization.mk K p hp)
    (hQ : Q = Projectivization.mk K q hq) :
    absoluteHeight Q ≤ B * absoluteHeight P + Real.log A / m := by
  rw [hP, hQ, absoluteHeight_mk hp, absoluteHeight_mk hq]
  exact GeomPointwise.pair hm hA hp hq w

theorem absolute_curve {P Q : Projectivization K (J → K)}
    {p q : J → K} {m : ℕ} {A : ℝ}
    (hm : 0 < m) (hA : 1 ≤ A) (hp : p ≠ 0) (hq : q ≠ 0)
    (w : Witness ![q] p ![2] m 3 A)
    (hP : P = Projectivization.mk K p hp)
    (hQ : Q = Projectivization.mk K q hq) :
    (3 / 2 : ℝ) * absoluteHeight P - (Real.log A / m) / 2 ≤ absoluteHeight Q := by
  rw [hP, hQ, absoluteHeight_mk hp, absoluteHeight_mk hq]
  exact GeomPointwise.curve hm hA hp hq w

end Q476.Growth
