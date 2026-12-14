import Q476.AlgoAbsoluteRelation

/-! Planning on 2026-12-13, 23:53:55–23:58:57 UTC.
A factor's Mahler measure is bounded by the sum of the absolute coefficients
of the given monic integer relation. The search can use a separate coefficient
bound for each candidate degree. Only integer arithmetic enters the bounds.
The divisor lemma shares the proof for both bounds and avoids constructing
an intermediate number field and bounding every embedding separately.
Check both bounds by specialization to the minimal polynomial. -/

namespace Q476.Algo.Absolute

open Polynomial

def coeffBoundAt (c : List ℤ) (k : ℕ) : ℕ :=
  k.choose (k / 2) * ((c.map Int.natAbs).sum + 1)

def coeffBound (c : List ℤ) : ℕ :=
  coeffBoundAt c c.length

private theorem cast_natAbs_eq_norm (z : ℤ) : (z.natAbs : ℝ) = ‖z‖ := by
  calc
    (z.natAbs : ℝ) = ((z.natAbs : ℤ) : ℝ) := by rw [Int.cast_natCast]
    _ = ‖z‖ := by rw [Int.natCast_natAbs, Int.cast_abs, Int.norm_eq_abs]

private theorem relation_measure (c : List ℤ) :
    (monicRelation c).mapMahlerMeasure (Int.castRingHom ℂ) ≤
      (((c.map Int.natAbs).sum + 1 : ℕ) : ℝ) := by
  have hsum : (c.map Int.natAbs).sum = ∑ i : Fin c.length, (c.get i).natAbs := by
    calc
      (c.map Int.natAbs).sum = ((List.ofFn c.get).map Int.natAbs).sum := by
        rw [List.ofFn_get]
      _ = _ := by simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  have top : (monicRelation c).coeff (monicRelation c).natDegree = 1 :=
    monicRelation_monic c
  refine ((monicRelation c).mapMahlerMeasure_le_sum_norm_coeff
    (Int.castRingHom ℂ) Complex.isometry_intCast).trans_eq ?_
  rw [Polynomial.sum_over_range _ (f := fun _ (a : ℤ) => ‖a‖) (by intro i; simp),
    Finset.sum_range_succ, top, norm_one,
    monicRelation_degree, ← Fin.sum_univ_eq_sum_range, hsum,
    Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  apply congrArg (· + (1 : ℝ))
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [monicRelation_coeff_low c i, cast_natAbs_eq_norm]

private theorem factor_measure {p q : ℤ[X]} (h : p ∣ q) (hq : q ≠ 0) :
    p.mapMahlerMeasure (Int.castRingHom ℂ) ≤ q.mapMahlerMeasure (Int.castRingHom ℂ) := by
  obtain ⟨r, rfl⟩ := h
  have hr : r ≠ 0 := fun hzero => hq (by rw [hzero, mul_zero])
  rw [mapMahlerMeasure_mul]
  exact le_mul_of_one_le_right (mapMahlerMeasure_nonneg _ _)
    (one_le_mahlerMeasure_of_ne_zero hr)

theorem coeffBoundAt_of_dvd (c : List ℤ) (p : ℤ[X]) (h : p ∣ monicRelation c)
    (k : ℕ) (hk : p.natDegree ≤ k) (i : ℕ) :
    (p.coeff i).natAbs ≤ coeffBoundAt c k := by
  have hchoose := (Nat.choose_le_choose i hk).trans (Nat.choose_le_middle i k)
  have hmeasure := (factor_measure h (monicRelation_monic c).ne_zero).trans
    (relation_measure c)
  suffices bound : ((p.coeff i).natAbs : ℝ) ≤ (coeffBoundAt c k : ℝ) from
    Nat.cast_le.mp bound
  rw [cast_natAbs_eq_norm, coeffBoundAt, Nat.cast_mul]
  refine (norm_coeff_le_choose_mul_mapMahlerMeasure (Int.castRingHom ℂ)
    Complex.isometry_intCast i p).trans ?_
  exact mul_le_mul (Nat.cast_le.mpr hchoose) hmeasure
    (mapMahlerMeasure_nonneg _ _) (Nat.cast_nonneg _)

variable {L : Type*} [Field L] [CharZero L]

theorem coeffBoundAt_spec (c : List ℤ) (y : L) (hy : aeval y (monicRelation c) = 0)
    (i : ℕ) : ((minpoly ℤ y).coeff i).natAbs ≤ coeffBoundAt c (minpoly ℤ y).natDegree := by
  have hi : IsIntegral ℤ y := ⟨monicRelation c, monicRelation_monic c, hy⟩
  exact coeffBoundAt_of_dvd c _ (minpoly.isIntegrallyClosed_dvd hi hy) _ le_rfl i

theorem coeffBound_spec (c : List ℤ) (y : L) (hy : aeval y (monicRelation c) = 0)
    (i : ℕ) : ((minpoly ℤ y).coeff i).natAbs ≤ coeffBound c := by
  have hi : IsIntegral ℤ y := ⟨monicRelation c, monicRelation_monic c, hy⟩
  have hdvd := minpoly.isIntegrallyClosed_dvd hi hy
  have hdegree := natDegree_le_of_dvd hdvd (monicRelation_monic c).ne_zero
  exact coeffBoundAt_of_dvd c _ hdvd c.length (hdegree.trans_eq (monicRelation_degree c)) i

end Q476.Algo.Absolute
