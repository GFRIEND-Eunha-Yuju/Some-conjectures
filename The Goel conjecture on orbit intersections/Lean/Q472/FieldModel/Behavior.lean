import Q472.FieldModel.Selected

/-!
# The orbits represented by the constant and polynomial labels

These identities apply to every point on the progression, including the
first. They cover zero-dimensional matrices and empty active families.
-/

namespace Q472.FieldModel.Behavior

open Q472.Spectrum

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
  [DecidableEq K] [Encodable K] {A : Module.End K (ι → K)} {z : ι → K}
  {M r k : ℕ} (D : Branch.Data A z M r k)

theorem constant_orbit (ht : Labels.classify D.s D.d = .constant) (n : ℕ) :
    (A ^ (M * (n + k) + r)) z = (A ^ (M * k + r)) z := by
  have hfix (a : K) (ha : a ∈ D.s) : (A ^ M) (D.x a) = D.x a := by
    obtain hempty | ⟨hs, hd⟩ := (Labels.constant_iff _ _).mp ht
    · simp [hempty] at ha
    · have ha1 : a = 1 := by
        rw [hs, Finset.mem_singleton] at ha
        exact ha
      subst a
      have hzero := (D.terminal 1 ha).2.2
      rw [hd, zero_add, pow_one, one_smul, LinearMap.sub_apply] at hzero
      exact sub_eq_zero.mp hzero
  have hpow (a : K) (ha : a ∈ D.s) : ((A ^ M) ^ n) (D.x a) = D.x a := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Module.End.mul_apply, hfix a ha, ih]
  have start (m : ℕ) :
      (A ^ (M * m + r)) z = ((A ^ M) ^ m) ((A ^ r) z) := by
    rw [pow_add, pow_mul, Module.End.mul_apply]
  rw [start (n + k), start k, pow_add (A ^ M) n k, Module.End.mul_apply,
    D.sum_eq, map_sum]
  exact Finset.sum_congr rfl hpow

theorem polynomial_orbit (ht : Labels.classify D.s D.d = .polynomial)
    (i : ↥D.s) (n : ℕ) (l : ι) :
    (A ^ (M * (n + k) + r)) z l = (D.poly i l).eval (n : K) := by
  have hs := ((Labels.polynomial_iff _ _).mp ht).1
  have hu (j : ↥D.s) : j.val = 1 := by
    exact Finset.mem_singleton.mp
      ((congrArg (fun s : Finset K => j.val ∈ s) hs).mp j.property)
  rw [D.expansion, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · have he : (D.base i : K) = 1 := hu i
    rw [he, one_pow, one_mul]
  · intro j _ hji
    exact (hji (Subtype.ext ((hu j).trans (hu i).symm))).elim

variable [Encodable (ι → K)] (T : Matrix ι ι K) (hT : T.toLin' = A ^ M)

/-- The computed row reads an entire power directly over the number field. -/
theorem read_power (i : ↥D.s) (n : ℕ) :
    (∑ l, Jordan.row D T hT i.val 0 l * (A ^ (M * (n + k) + r)) z l) =
      (D.base i : K) ^ n := by
  have he (j : ↥D.s) :
      (∑ l, Jordan.row D T hT i.val 0 l * (D.poly j l).eval (n : K)) =
        if j.val = i.val then 1 else 0 := by
    have hc := congrArg (Polynomial.evalRingHom (n : K))
      (Jordan.read_constant D T hT i.val j)
    rw [map_sum] at hc
    change (∑ l, (Polynomial.C (Jordan.row D T hT i.val 0 l) *
      D.poly j l).eval (n : K)) =
      (Polynomial.C (if j.val = i.val then (1 : K) else 0)).eval (n : K) at hc
    simpa only [Polynomial.eval_mul, Polynomial.eval_C] using hc
  simp_rw [D.expansion n, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp_rw [mul_left_comm _ ((D.base i : K) ^ n), ← Finset.mul_sum]
    rw [he i, if_pos rfl, mul_one]
  · intro j _ hji
    have hne : j.val ≠ i.val := fun h => hji (Subtype.ext h)
    simp_rw [mul_left_comm _ ((D.base j : K) ^ n), ← Finset.mul_sum]
    rw [he j, if_neg hne, mul_zero]

end Q472.FieldModel.Behavior
