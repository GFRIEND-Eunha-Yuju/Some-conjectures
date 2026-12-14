import Q474.Counter.Derivative
import Q474.Counter.BinomialUnit
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

/-! A two-term Laurent polynomial is geometrically squarefree in characteristic zero. -/

namespace Q474.Counter

open AddMonoidAlgebra

variable {K A : Type*} [Field K] [CharZero K] [AddCommGroup A]

theorem dvd_euler_of_square_dvd (w : A →+ ℤ) {p f : AddMonoidAlgebra K A}
    (h : p * p ∣ f) : p ∣ euler w f := by
  obtain ⟨q, rfl⟩ := h
  rw [euler_mul, euler_mul]
  exact dvd_add (dvd_mul_of_dvd_left
    (dvd_add (dvd_mul_left p _) (dvd_mul_right p _)) _)
      (dvd_mul_of_dvd_left (dvd_mul_right p p) _)

theorem binomial_squarefree (w : A →+ ℤ) {a b : A} {c d : K}
    (hw : w a ≠ w b) (hc : c ≠ 0) (_hd : d ≠ 0) :
    Squarefree (single a c + single b d : AddMonoidAlgebra K A) := by
  intro p hp
  have hder := dvd_euler_of_square_dvd w hp
  have hdiv := (dvd_mul_right p p).trans hp
  have he : euler w (single a c + single b d : AddMonoidAlgebra K A) =
      single a (((w a : K) - (w b : K)) * c) +
      single 0 (w b : K) * (single a c + single b d) := by
    rw [euler_add, euler_single, euler_single, mul_add, single_mul_single,
      single_mul_single, zero_add, zero_add, ← add_assoc, ← single_add,
      sub_mul, sub_add_cancel]
  have hmono := dvd_sub hder (dvd_mul_of_dvd_right hdiv (single 0 (w b : K)))
  rw [he, add_sub_cancel_right] at hmono
  have hn : ((w a : K) - (w b : K)) * c ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (Int.cast_injective.ne hw)) hc
  apply isUnit_of_dvd_one
  apply hmono.trans
  refine ⟨single (-a) ((((w a : K) - (w b : K)) * c)⁻¹), ?_⟩
  rw [single_mul_single, add_neg_cancel, mul_inv_cancel₀ hn, one_def]

theorem binomial_has_simple_factor [WfDvdMonoid (AddMonoidAlgebra K A)]
    (w : A →+ ℤ) {a b : A} {c d : K} (hw : w a ≠ w b) (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ p : AddMonoidAlgebra K A, Irreducible p ∧ p ∣ single a c + single b d ∧
      ¬ p ^ 2 ∣ single a c + single b d := by
  have hs := binomial_squarefree w hw hc hd
  obtain ⟨p, hp, hdiv⟩ := WfDvdMonoid.exists_irreducible_factor
    (binomial_not_isUnit w hw hc hd) hs.ne_zero
  refine ⟨p, hp, hdiv, fun h => hp.not_isUnit (hs p ?_)⟩
  rwa [← pow_two]

end Q474.Counter
