import Mathlib

/-!
# Coordinate polynomials of a primary orbit

Section 3 uses a splitting field of characteristic zero. Only the restriction
of the nilpotence relation to the starting vector is needed. A row separating
its iterates gives a polynomial identity before evaluation at any integer.
-/

namespace Q472.Spectrum.PolynomialOrbit

open Polynomial

variable {K : Type*} [Field K]

theorem pow_apply_eq_sum {V : Type*} [AddCommGroup V] [Module K V]
    (A T : Module.End K V) (a : K) (x : V) (d n : ℕ)
    (hA : A = a • (1 : Module.End K V) + T) (hnext : (T ^ (d + 1)) x = 0) :
    (A ^ n) x = ∑ i : Fin (d + 1),
      ((n.choose i.val : K) * a ^ (n - i.val)) • (T ^ i.val) x := by
  have hcomm : Commute T (a • (1 : Module.End K V)) := by
    show T * (a • (1 : Module.End K V)) = (a • (1 : Module.End K V)) * T
    rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hcast (m : ℕ) : (m : Module.End K V) = (m : K) • (1 : Module.End K V) := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
  have eval_sum (f : ℕ → Module.End K V) :
      (∑ i ∈ Finset.range (n + 1), f i) x = ∑ i ∈ Finset.range (n + 1), f i x := by
    let ev : Module.End K V →+ V :=
      { toFun := fun g => g x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact map_sum ev f (Finset.range (n + 1))
  calc
    (A ^ n) x = ∑ i ∈ Finset.range (n + 1),
        ((n.choose i : K) * a ^ (n - i)) • (T ^ i) x := by
      rw [hA, add_comm _ T, hcomm.add_pow n, eval_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hcast (n.choose i), mul_smul_comm, mul_one, _root_.smul_pow, one_pow,
        mul_smul_comm, mul_one, LinearMap.smul_apply, LinearMap.smul_apply, mul_smul]
    _ = ∑ i ∈ Finset.range (d + 1),
        ((n.choose i : K) * a ^ (n - i)) • (T ^ i) x := by
      rcases le_total n d with h | h
      · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) ?_
        intro i _ hi
        rw [Finset.mem_range] at hi
        rw [Nat.choose_eq_zero_of_lt (show n < i by omega), Nat.cast_zero, zero_mul, zero_smul]
      · symm
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) ?_
        intro i _ hi
        rw [Finset.mem_range] at hi
        have hzero : (T ^ i) x = 0 := by
          have he : i = (i - (d + 1)) + (d + 1) := by omega
          rw [he, pow_add, Module.End.mul_apply, hnext, map_zero]
        rw [hzero, smul_zero]
    _ = _ := Finset.sum_range (fun i : ℕ =>
      ((n.choose i : K) * a ^ (n - i)) • (T ^ i) x)

noncomputable def weight (a : K) (j : ℕ) : Polynomial K :=
  C ((j.factorial : K)⁻¹) * descPochhammer K j * C ((a ^ j)⁻¹)

@[simp] theorem weight_zero (a : K) : weight a 0 = 1 := by
  simp [weight, descPochhammer_zero]

theorem eval_weight [CharZero K] (a : K) (j n : ℕ) :
    (weight a j).eval (n : K) = (n.choose j : K) * (a ^ j)⁻¹ := by
  have hf : (j.factorial : K) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero j
  simp only [weight, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hf, one_mul]

theorem scaled_eval [CharZero K] (a : K) (ha : a ≠ 0) (j n : ℕ) :
    a ^ n * (weight a j).eval (n : K) = (n.choose j : K) * a ^ (n - j) := by
  rw [eval_weight]
  rcases le_or_gt j n with h | h
  · have hpow : a ^ n = a ^ (n - j) * a ^ j := by
      rw [← pow_add, Nat.sub_add_cancel h]
    calc
      _ = (n.choose j : K) * a ^ (n - j) * (a ^ j * (a ^ j)⁻¹) := by
        rw [hpow]
        ac_rfl
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero j ha), mul_one]
  · simp [Nat.choose_eq_zero_of_lt h]

variable {ι : Type*}

noncomputable def poly (A : Module.End K (ι → K)) (a : K) (x : ι → K)
    (d : ℕ) (l : ι) : Polynomial K :=
  ∑ i : Fin (d + 1), weight a i.val * C (((A - a • 1) ^ i.val) x l)

theorem expansion [CharZero K] (A : Module.End K (ι → K)) (a : K) (ha : a ≠ 0)
    (x : ι → K) (d : ℕ) (hnext : ((A - a • 1) ^ (d + 1)) x = 0)
    (n : ℕ) (l : ι) :
    (A ^ n) x l = a ^ n * (poly A a x d l).eval (n : K) := by
  rw [pow_apply_eq_sum A (A - a • 1) a x d n (by abel) hnext, Finset.sum_apply]
  have heval : (poly A a x d l).eval (n : K) =
      ∑ i : Fin (d + 1), (weight a i.val).eval (n : K) * (((A - a • 1) ^ i.val) x l) := by
    unfold poly
    change (evalRingHom (n : K)) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    change (weight a i.val * C (((A - a • 1) ^ i.val) x l)).eval (n : K) = _
    rw [eval_mul, eval_C]
  rw [heval, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, scaled_eval a ha]

/-- A scalar row selecting the first vector of a chain evaluates the entire
coordinate polynomial to the prescribed constant. -/
theorem read_poly [Fintype ι] (A : Module.End K (ι → K)) (a : K) (x : ι → K)
    (d : ℕ) (r : ι → K) (b : K)
    (hread : ∀ i : Fin (d + 1),
      ∑ l, r l * (((A - a • 1) ^ i.val) x l) = if i.val = 0 then b else 0) :
    (∑ l, C (r l) * poly A a x d l) = C b := by
  have hpiece (i : Fin (d + 1)) :
      (∑ l, C (r l) * (weight a i.val * C (((A - a • 1) ^ i.val) x l))) =
        weight a i.val * C (if i.val = 0 then b else 0) := by
    rw [← hread i, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [map_mul, mul_left_comm]
  simp only [poly, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hpiece]
  rw [Finset.sum_eq_single_of_mem (0 : Fin (d + 1)) (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    have hi' : i.val ≠ 0 := fun he => hi (Fin.ext he)
    simp [hi']

end Q472.Spectrum.PolynomialOrbit
