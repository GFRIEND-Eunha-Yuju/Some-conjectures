import Q474.Geometry.Characters
import Q474.Geometry.LogBasis

/-!
On a chart of the projective graph with denominator the character indexed
by e, the hyperplane equation is a Laurent sum with exponents u - e.
All its character ratios are regular. The non-cancellation statement in
the function field also works without this last regularity assumption.
-/

namespace Q474.Geometry

variable {K F κ : Type*} [Field K] [Field F] [Algebra K F] [Fintype κ]

/-- Multiply the graph equation by its denominator in the function field. -/
theorem graph_sum_mul_character (x : κ → F) (hx : ∀ j, x j ≠ 0)
    (s : Finset (κ → ℤ)) (e : κ → ℤ) (c : (κ → ℤ) → K) :
    (∑ u ∈ s, c u • (∏ j, x j ^ (u j - e j))) * (∏ j, x j ^ e j) =
      ∑ u ∈ s, c u • (∏ j, x j ^ u j) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [smul_mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg (fun a : F => c u • a) ?_
  apply Finset.prod_congr rfl
  intro j _
  rw [← zpow_add₀ (hx j), sub_add_cancel]

theorem graph_sum_eq_div (x : κ → F) (hx : ∀ j, x j ≠ 0)
    (s : Finset (κ → ℤ)) (e : κ → ℤ) (c : (κ → ℤ) → K) :
    (∑ u ∈ s, c u • (∏ j, x j ^ (u j - e j))) =
      (∑ u ∈ s, c u • (∏ j, x j ^ u j)) / (∏ j, x j ^ e j) := by
  have hne : (∏ j, x j ^ e j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hx j)
  exact (eq_div_iff hne).mpr (graph_sum_mul_character x hx s e c)

/-- A valuation ring provides a regular chart for every nonempty support.
The comparison is applied only to the characters themselves. -/
theorem exists_graph_chart (R : Subalgebra K F)
    (compareRatio : ∀ a b : F, a / b ∈ R ∨ b / a ∈ R)
    (x : κ → F) (hx : ∀ j, x j ≠ 0)
    (s : Finset (κ → ℤ)) (hs : s.Nonempty) :
    ∃ e ∈ s, ∀ u ∈ s, (∏ j, x j ^ (u j - e j)) ∈ R := by
  classical
  have ratio (u e : κ → ℤ) :
      (∏ j, x j ^ (u j - e j)) = (∏ j, x j ^ u j) / (∏ j, x j ^ e j) := by
    simpa only [Finset.sum_singleton, one_smul] using
      graph_sum_eq_div x hx {u} e (fun _ => (1 : K))
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s _ ih =>
    by_cases h : s.Nonempty
    · obtain ⟨e, he, hreg⟩ := ih h
      rcases compareRatio (∏ j, x j ^ i j) (∏ j, x j ^ e j) with hi | hi
      · refine ⟨e, Finset.mem_insert_of_mem he, ?_⟩
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rwa [ratio]
        · exact hreg u hu
      · refine ⟨i, Finset.mem_insert_self _ _, ?_⟩
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · simp
        rw [← ratio] at hi
        have hmul := R.mul_mem (hreg u hu) hi
        rw [← Finset.prod_mul_distrib] at hmul
        have hprod (j : κ) :
            x j ^ (u j - e j) * x j ^ (e j - i j) = x j ^ (u j - i j) := by
          rw [← zpow_add₀ (hx j), sub_add_sub_cancel]
        simpa only [hprod] using hmul
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      exact ⟨i, Finset.mem_insert_self _ _, by simp⟩

variable [DecidableEq κ] [CharZero K]

/-- A unit logarithmic determinant prevents the graph equation from
belonging to any invariant proper ideal of the local ring. -/
theorem graph_sum_not_mem (R : Subalgebra K F) (I : Ideal R)
    (proper : (1 : R) ∉ I) (x : κ → F) (hx : ∀ j, x j ≠ 0)
    (T : κ → F →ₗ[K] F) (J : Matrix κ κ R)
    (leibniz : ∀ i y z, T i (y * z) = T i y * z + y * T i z)
    (stable : ∀ i (a : R), a ∈ I → T i (a : F) ∈ idealInField R I)
    (entries : ∀ i j, T i (x j) = (J i j : F) * x j) (det : IsUnit J.det)
    (s : Finset (κ → ℤ)) (e : κ → ℤ) (he : e ∈ s)
    (c : (κ → ℤ) → K) (hc : c e ≠ 0) :
    (∑ u ∈ s, c u • (∏ j, x j ^ (u j - e j))) ∉ idealInField R I := by
  classical
  have hinv : ∀ i v, v ∈ idealInField R I → T i v ∈ idealInField R I := by
    rintro i _ ⟨a, ha, rfl⟩
    exact stable i a ha
  obtain ⟨D, hmul, hcoord, hstable⟩ :=
    exists_euler_of_logJacobian R (idealInField R I) x T J
      (idealInField_mul_mem R I) leibniz hinv entries det
  have hone : (1 : F) ∉ idealInField R I :=
    fun h => proper ((mem_idealInField R I 1).mp h)
  have hzero : (0 : κ → ℤ) ∈ s.image (fun u => u - e) :=
    Finset.mem_image.mpr ⟨e, he, sub_self e⟩
  have hinj : Set.InjOn (fun u => u - e) (↑s : Set (κ → ℤ)) := by
    intro u _ v _ huv
    change u - e = v - e at huv
    simpa only [sub_add_cancel] using congrArg (fun w => w + e) huv
  have h := laurent_not_mem_of_constant x hx (idealInField R I) hone D
    hmul hcoord hstable (s.image (fun u => u - e)) hzero
    (fun v => c (v + e)) (by simpa using hc)
  rw [Finset.sum_image hinj] at h
  simpa only [sub_add_cancel, Pi.sub_apply] using h

/-- At a local ring (in particular a DVR) regularity of the coordinate
ratios upgrades non-cancellation to a unit factorization of the original
Laurent polynomial. -/
theorem graph_sum_unit_factor (R : Subalgebra K F) [IsLocalRing R]
    (x : κ → F) (hx : ∀ j, x j ≠ 0)
    (T : κ → F →ₗ[K] F) (J : Matrix κ κ R)
    (leibniz : ∀ i y z, T i (y * z) = T i y * z + y * T i z)
    (stable : ∀ i (a : R), a ∈ IsLocalRing.maximalIdeal R →
      T i (a : F) ∈ idealInField R (IsLocalRing.maximalIdeal R))
    (entries : ∀ i j, T i (x j) = (J i j : F) * x j) (det : IsUnit J.det)
    (s : Finset (κ → ℤ)) (e : κ → ℤ) (he : e ∈ s)
    (c : (κ → ℤ) → K) (hc : c e ≠ 0)
    (regular : ∀ u ∈ s, (∏ j, x j ^ (u j - e j)) ∈ R) :
    ∃ a : R, IsUnit a ∧
      (a : F) = (∑ u ∈ s, c u • (∏ j, x j ^ (u j - e j))) ∧
      (a : F) * (∏ j, x j ^ e j) = ∑ u ∈ s, c u • (∏ j, x j ^ u j) := by
  have hreg : (∑ u ∈ s, c u • (∏ j, x j ^ (u j - e j))) ∈ R :=
    R.sum_mem fun u hu => R.smul_mem (regular u hu) (c u)
  refine ⟨⟨_, hreg⟩, ?_, rfl, graph_sum_mul_character x hx s e c⟩
  apply (notMem_maximalIdealInField R _).mp
  exact graph_sum_not_mem R (IsLocalRing.maximalIdeal R)
    (IsLocalRing.notMem_maximalIdeal.mpr isUnit_one)
    x hx T J leibniz stable entries det s e he c hc

end Q474.Geometry
