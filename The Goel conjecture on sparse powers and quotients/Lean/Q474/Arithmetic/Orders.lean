import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Ring.Int.Defs

/-! Exact orders at an isolated factor, including the two prefactors of a quotient. -/
namespace Q474.Arithmetic
open scoped BigOperators

variable {K ι : Type*} [Field K]

/-- The finite part of an additive order. Its value at zero is never used. -/
structure FiniteOrder (K : Type*) [Field K] where
  ord : K → ℤ
  mul : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y

namespace FiniteOrder

variable (v : FiniteOrder K)

theorem at_one : v.ord 1 = 0 := by
  have h := v.mul (one_ne_zero : (1 : K) ≠ 0) one_ne_zero
  rw [one_mul] at h
  omega

theorem at_power {x : K} (hx : x ≠ 0) (n : ℕ) :
    v.ord (x ^ n) = (n : ℤ) * v.ord x := by
  induction n with
  | zero => simp [v.at_one]
  | succ n ih =>
    rw [pow_succ, v.mul (pow_ne_zero n hx) hx, ih]
    have h : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul]

theorem at_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    v.ord (x / y) = v.ord x - v.ord y := by
  apply eq_sub_iff_add_eq.mpr
  rw [← v.mul (div_ne_zero hx hy) hy, div_mul_cancel₀ x hy]

theorem at_product (s : Finset ι) (f : ι → K) (e : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    v.ord (∏ i ∈ s, f i ^ e i) = ∑ i ∈ s, (e i : ℤ) * v.ord (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.at_one]
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hfi := hf i (Finset.mem_insert_self i s)
    have hp : (∏ j ∈ s, f j ^ e j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ (hs j hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, v.mul (pow_ne_zero _ hfi) hp,
      v.at_power hfi, ih hs]

theorem at_isolated [Fintype ι] {c : K} (hc : c ≠ 0) (hvc : v.ord c = 0)
    (f : ι → K) (e : ι → ℕ) (hf : ∀ i, f i ≠ 0) (i : ι)
    (hi : v.ord (f i) = 1) (hrest : ∀ j, j ≠ i → v.ord (f j) = 0) :
    v.ord (c * ∏ j, f j ^ e j) = (e i : ℤ) := by
  have hp : (∏ j, f j ^ e j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hf j)
  rw [v.mul hc hp, hvc, zero_add, v.at_product _ f e (fun j _ => hf j),
    Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hji
    simp [hrest j hji]
  · simp

theorem quotient_negative [Fintype ι] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hva : v.ord a = 0) (hvb : v.ord b = 0)
    (f : ι → K) (e d : ι → ℕ) (hf : ∀ j, f j ≠ 0) (i : ι)
    (hi : v.ord (f i) = 1) (hrest : ∀ j, j ≠ i → v.ord (f j) = 0)
    (hlt : e i < d i) :
    v.ord ((a * ∏ j, f j ^ e j) / (b * ∏ j, f j ^ d j)) < 0 := by
  have hp (c : ι → ℕ) : (∏ j, f j ^ c j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hf j)
  rw [v.at_div (mul_ne_zero ha (hp e)) (mul_ne_zero hb (hp d)),
    v.at_isolated ha hva f e hf i hi hrest, v.at_isolated hb hvb f d hf i hi hrest]
  omega

end FiniteOrder
end Q474.Arithmetic
