import Q472.PolynomialCase.Samples

/-!
An executable natural-root bound from rational samples. Interpolate at
0,...,D, clear denominators, and use divisibility of the difference of
two integer values by the difference of their arguments.
-/

namespace Q472.PolynomialCase.Bound

open Polynomial

private def weight (s : Finset ℕ) (f : ℚ → ℚ) (i : ℕ) : ℚ :=
  f i / ∏ j ∈ s.erase i, ((i : ℚ) - j)

private def scale (s : Finset ℕ) (f : ℚ → ℚ) : ℕ :=
  ∏ i ∈ s, (weight s f i).den

private def numerator (s : Finset ℕ) (f : ℚ → ℚ) (i : ℕ) : ℤ :=
  (weight s f i).num * ((∏ j ∈ s.erase i, (weight s f j).den : ℕ) : ℤ)

private def value (s : Finset ℕ) (f : ℚ → ℚ) (x : ℤ) : ℤ :=
  ∑ i ∈ s, numerator s f i * ∏ j ∈ s.erase i, (x - j)

def cutoff (D : ℕ) (f : ℚ → ℚ) : ℕ :=
  D + ∑ i ∈ Finset.range (D + 1), (value (Finset.range (D + 1)) f i).natAbs

private noncomputable def basis (s : Finset ℕ) : Polynomial ℚ :=
  ∏ i ∈ s, (X - C (i : ℚ))

private theorem eval_basis (s : Finset ℕ) (x : ℚ) :
    (basis s).eval x = ∏ i ∈ s, (x - i) := by
  unfold basis
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, eval_mul, eval_sub, eval_X, eval_C, ih]

private theorem degree_basis (s : Finset ℕ) : (basis s).natDegree ≤ s.card := by
  unfold basis
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_sub_C, add_comm 1]
    exact Nat.add_le_add_right ih 1

private noncomputable def interpolate (s : Finset ℕ) (f : ℚ → ℚ) : Polynomial ℚ :=
  ∑ i ∈ s, C (weight s f i) * basis (s.erase i)

private theorem sample (s : Finset ℕ) (f : ℚ → ℚ) (i : ℕ) (hi : i ∈ s) :
    (interpolate s f).eval (i : ℚ) = f i := by
  unfold interpolate
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single_of_mem i hi]
  · rw [eval_mul, eval_C, eval_basis]
    unfold weight
    apply div_mul_cancel₀
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    apply sub_ne_zero.mpr
    exact fun h => (Finset.mem_erase.mp hj).1 (Nat.cast_injective h.symm)
  · intro j _ hji
    rw [eval_mul, eval_C, eval_basis]
    have hz : (∏ k ∈ s.erase j, ((i : ℚ) - k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji, hi⟩) (sub_self _)
    rw [hz, mul_zero]

private theorem degree_interpolate (D : ℕ) (f : ℚ → ℚ) :
    (interpolate (Finset.range (D + 1)) f).natDegree ≤ D := by
  unfold interpolate
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro i hi
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  refine (degree_basis _).trans ?_
  rw [Finset.card_erase_of_mem hi, Finset.card_range]
  omega

private theorem cast_num (s : Finset ℕ) (f : ℚ → ℚ) (i : ℕ) (hi : i ∈ s) :
    (numerator s f i : ℚ) = (scale s f : ℚ) * weight s f i := by
  have hden : ((weight s f i).den : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (weight s f i).den_ne_zero
  unfold numerator scale
  rw [← Finset.mul_prod_erase s (fun j => (weight s f j).den) hi,
    Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
    (div_eq_iff hden).mp (Rat.num_div_den (weight s f i))]
  ring

private theorem cast_value (s : Finset ℕ) (f : ℚ → ℚ) (x : ℕ) :
    (value s f x : ℚ) = (scale s f : ℚ) * (interpolate s f).eval (x : ℚ) := by
  unfold value interpolate
  rw [Int.cast_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Int.cast_mul, cast_num s f i hi, Int.cast_prod, eval_mul, eval_C, eval_basis, mul_assoc]
  simp only [Int.cast_sub, Int.cast_natCast]

private theorem diff_prod (s : Finset ℕ) (x y : ℤ) :
    x - y ∣ (∏ j ∈ s, (x - j)) - ∏ j ∈ s, (y - j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h (b c : ℤ) : (x - a) * b - (y - a) * c =
        (x - y) * b + (y - a) * (b - c) := by ring
    rw [h]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)

private theorem diff_value (s : Finset ℕ) (f : ℚ → ℚ) (x y : ℤ) :
    x - y ∣ value s f x - value s f y := by
  unfold value
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (diff_prod _ x y) _

theorem root_le (D : ℕ) (f : ℚ → ℚ) (p : Polynomial ℚ) (hd : p.natDegree ≤ D)
    (he : ∀ t, p.eval t = f t) (hp : p ≠ 0) (n : ℕ) (hn : f n = 0) :
    n ≤ cutoff D f := by
  let s := Finset.range (D + 1)
  have hmem (i : Fin (D + 1)) : i.val ∈ s := Finset.mem_range.mpr i.isLt
  have heq : p = interpolate s f := by
    apply Q472.PolynomialCase.Samples.eq_by_samples D p _ hd (degree_interpolate D f)
    intro i
    rw [he, sample s f i.val (hmem i)]
  have hcast (x : ℕ) : (value s f x : ℚ) = (scale s f : ℚ) * f x := by
    rw [cast_value, ← heq, he]
  have hz : value s f n = 0 := by
    have hc := hcast n
    rw [hn, mul_zero] at hc
    exact Int.cast_eq_zero.mp hc
  have hex : ∃ i : Fin (D + 1), f i.val ≠ 0 := by
    by_contra! h
    apply hp
    apply Q472.PolynomialCase.Samples.eq_by_samples D p 0 hd (by simp)
    intro i
    rw [he, h i, eval_zero]
  obtain ⟨i, hi⟩ := hex
  have hscale : scale s f ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => (weight s f j).den_ne_zero
  have hne : value s f i.val ≠ 0 := by
    intro h
    have hc := hcast i.val
    rw [h, Int.cast_zero] at hc
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hscale) hi) hc.symm
  have hdvd := diff_value s f n i.val
  rw [hz, zero_sub, dvd_neg] at hdvd
  have hle : ((n : ℤ) - i.val).natAbs ≤ (value s f i.val).natAbs := by
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
    obtain ⟨a, ha⟩ := hdvd
    rw [ha, Int.natAbs_mul]
    exact dvd_mul_right _ _
  have hsum : (value s f i.val).natAbs ≤ ∑ j ∈ s, (value s f j).natAbs :=
    Finset.single_le_sum (f := fun j : ℕ => (value s f (j : ℤ)).natAbs)
      (fun _ _ => Nat.zero_le _) (hmem i)
  change n ≤ D + ∑ j ∈ s, (value s f j).natAbs
  have := i.isLt
  omega

end Q472.PolynomialCase.Bound
