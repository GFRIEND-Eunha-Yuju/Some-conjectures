import Mathlib
import Q476.GrowthFiniteFieldData

/-! A common denominator and a uniform Archimedean coefficient bound.
The integer coordinates found by the fraction search are used directly. -/

namespace Q476.Growth.NumberFieldCodes

open NumberField

variable {K : Type*} [Field K] [NumberField K] (codes : NumberFieldCodes K)

/-- The initial rational boxes suffice for an upper bound. -/
def numeratorBound (s : Fin codes.basis.rank → ℤ) : ℕ :=
  Finset.univ.sup fun i =>
    ⌈(complexSize
      (linearInterval s (fun j => (codes.re i j).interval))
      (linearInterval s (fun j => (codes.im i j).interval))).upper 0⌉₊

theorem norm_le_numeratorBound (s : Fin codes.basis.rank → ℤ) (σ : K →+* ℂ) :
    ‖σ (codes.basis.combine s : K)‖ ≤ (codes.numeratorBound s : ℝ) := by
  obtain ⟨b, table⟩ := codes.basis.valid
  obtain ⟨e, he⟩ := codes.correct
  obtain ⟨i, rfl⟩ := e.surjective σ
  have coord : ∀ j, s j = b.repr (codes.basis.combine s) j := by
    intro j
    simp only [BasisTable.combine, table]
    exact (congrFun (b.repr_sum_self s) j).symm
  have re : ∀ j, (codes.re i j).interval.Encloses (e i (b j : K)).re := by
    intro j
    rw [← table j]
    exact RealCode.encloses (he i j).1
  have im : ∀ j, (codes.im i j).interval.Encloses (e i (b j : K)).im := by
    intro j
    rw [← table j]
    exact RealCode.encloses (he i j).2
  have enclosure := complexSize_encloses (z := e i (codes.basis.combine s : K))
    (linearInterval_re b (e i) (codes.basis.combine s) coord re)
    (linearInterval_im b (e i) (codes.basis.combine s) coord im)
  have ceil_bound (q : ℚ) : (q : ℝ) ≤ (⌈q⌉₊ : ℝ) := by
    exact_mod_cast Nat.le_ceil q
  refine (enclosure.bounds 0).2.trans ((ceil_bound _).trans ?_)
  exact Nat.cast_le.mpr (Finset.le_sup (f := fun k =>
    ⌈(complexSize
      (linearInterval s (fun j => (codes.re k j).interval))
      (linearInterval s (fun j => (codes.im k j).interval))).upper 0⌉₊)
    (Finset.mem_univ i))

variable [DecidableEq K]

/-- A single pass shares the search between the two outputs. -/
def coeffData : List K → ℕ × ℕ
  | [] => (1, 0)
  | x :: xs =>
    let a := codes.basis.fraction x
    let rest := coeffData xs
    (a.1 * rest.1, max (codes.numeratorBound a.2) rest.2)

def coeffDen (xs : List K) : ℕ := (codes.coeffData xs).1

def coeffBound (xs : List K) : ℕ := (codes.coeffData xs).2

theorem coeffDen_pos (xs : List K) : 0 < codes.coeffDen xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    exact Nat.mul_pos (Nat.pos_of_ne_zero (codes.basis.fraction_spec x).1) ih

theorem coeffDen_dvd (xs : List K) {x : K} (hx : x ∈ xs) :
    (codes.basis.fraction x).1 ∣ codes.coeffDen xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    change _ ∣ (codes.basis.fraction y).1 * codes.coeffDen ys
    rcases List.mem_cons.mp hx with rfl | h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

theorem coeffDen_integral (xs : List K) {x : K} (hx : x ∈ xs) :
    IsIntegral ℤ ((codes.coeffDen xs : K) * x) := by
  obtain ⟨m, hm⟩ := codes.coeffDen_dvd xs hx
  rw [hm, Nat.cast_mul, mul_comm _ (m : K), mul_assoc, (codes.basis.fraction_spec x).2]
  have integral : IsIntegral ℤ (m : K) := by
    simpa only [RingOfIntegers.coe_eq_algebraMap, map_natCast] using
      (m : 𝓞 K).isIntegral_coe
  exact integral.mul (codes.basis.combine (codes.basis.fraction x).2).isIntegral_coe

theorem norm_le_coeffBound (xs : List K) {x : K} (hx : x ∈ xs) (σ : K →+* ℂ) :
    ‖σ x‖ ≤ (codes.coeffBound xs : ℝ) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    change _ ≤ ((max (codes.numeratorBound (codes.basis.fraction y).2)
      (codes.coeffBound ys) : ℕ) : ℝ)
    rcases List.mem_cons.mp hx with h | h
    · subst y
      refine le_trans ?_ (Nat.cast_le.mpr (le_max_left _ _))
      have bound := codes.norm_le_numeratorBound (codes.basis.fraction x).2 σ
      rw [← (codes.basis.fraction_spec x).2, map_mul, map_natCast, norm_mul,
        Complex.norm_natCast] at bound
      have positive : 1 ≤ ((codes.basis.fraction x).1 : ℝ) := by
        exact_mod_cast (show 1 ≤ (codes.basis.fraction x).1 from
          Nat.pos_of_ne_zero (codes.basis.fraction_spec x).1)
      exact (le_mul_of_one_le_left (norm_nonneg _) positive).trans bound
    · exact (ih h).trans (Nat.cast_le.mpr (le_max_right _ _))

theorem le_coeffBound (xs : List K) {x : K} (hx : x ∈ xs) (v : InfinitePlace K) :
    v x ≤ (codes.coeffBound xs : ℝ) := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact codes.norm_le_coeffBound xs hx v.embedding

end Q476.Growth.NumberFieldCodes
