import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Finset.Max

/-! A weight separating the two exponents prevents a binomial from being a unit. -/

namespace Q474.Counter

variable {K A : Type*} [Field K] [AddCommGroup A]

/-- The coefficient of the product in degree `a + t` comes from just one pair.
    If the product is 1, this degree must be zero. -/
private theorem top_degree_eq_zero (w : A →+ ℤ) {a b t : A} {c d : K}
    {x : AddMonoidAlgebra K A} (hw : w b < w a) (hc : c ≠ 0)
    (ht : t ∈ x.coeff.support) (hmax : ∀ u ∈ x.coeff.support, w u ≤ w t)
    (hprod : (AddMonoidAlgebra.single a c + AddMonoidAlgebra.single b d) * x = 1) :
    a + t = 0 := by
  classical
  have hz : x.coeff (-b + (a + t)) = 0 := by
    by_contra hn
    have hle := hmax _ (Finsupp.mem_support_iff.mpr hn)
    rw [map_add, map_neg, map_add] at hle
    omega
  by_contra hne
  have hone : (1 : AddMonoidAlgebra K A).coeff (a + t) = 0 := by
    simp [AddMonoidAlgebra.one_def, hne]
  have he : c * x.coeff t = 0 := by
    simpa only [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_single_mul_apply, neg_add_cancel_left, hz, mul_zero,
      add_zero, hone] using
        congrArg (fun y : AddMonoidAlgebra K A => y.coeff (a + t)) hprod
  exact (mul_ne_zero hc (Finsupp.mem_support_iff.mp ht)) he

private theorem binomial_not_isUnit_gt (w : A →+ ℤ) {a b : A} {c d : K}
    (hw : w b < w a) (hc : c ≠ 0) (hd : d ≠ 0) :
    ¬ IsUnit ((AddMonoidAlgebra.single a c + AddMonoidAlgebra.single b d) :
      AddMonoidAlgebra K A) := by
  classical
  rintro ⟨u, hu⟩
  let x : AddMonoidAlgebra K A := ↑(u⁻¹)
  have hprod : (AddMonoidAlgebra.single a c + AddMonoidAlgebra.single b d) * x = 1 := by
    rw [← hu]
    exact u.val_inv
  have hx : x.coeff.support.Nonempty := by
    by_contra hempty
    have hzero : x.coeff = 0 :=
      Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hempty)
    have hxzero : x = 0 := AddMonoidAlgebra.coeff_eq_zero.mp hzero
    rw [hxzero, mul_zero] at hprod
    exact zero_ne_one hprod
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image x.coeff.support w hx
  obtain ⟨q, hq, hmin⟩ := Finset.exists_max_image x.coeff.support (-w) hx
  have ha := congrArg w (top_degree_eq_zero w hw hc hp hmax hprod)
  have hneg : (-w) a < (-w) b := by
    change -(w a) < -(w b)
    omega
  have hb := congrArg w (top_degree_eq_zero (-w) hneg hd hq hmin
    (show (AddMonoidAlgebra.single b d + AddMonoidAlgebra.single a c) * x = 1 by
      rw [add_comm]
      exact hprod))
  rw [map_add, map_zero] at ha hb
  have hle := hmax q hq
  omega

theorem binomial_not_isUnit (w : A →+ ℤ) {a b : A} {c d : K}
    (hw : w a ≠ w b) (hc : c ≠ 0) (hd : d ≠ 0) :
    ¬ IsUnit ((AddMonoidAlgebra.single a c + AddMonoidAlgebra.single b d) :
      AddMonoidAlgebra K A) := by
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · rw [add_comm]
    exact binomial_not_isUnit_gt w hlt hd hc
  · exact binomial_not_isUnit_gt w hgt hc hd

end Q474.Counter
