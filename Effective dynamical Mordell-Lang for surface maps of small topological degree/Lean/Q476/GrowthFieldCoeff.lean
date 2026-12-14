import Mathlib
import Q476.GrowthField

/-! Coefficient bounds from arbitrary certified field arithmetic.
The numerator and denominator are independently accessible, and the
bound needs only the numerator. -/

namespace Q476.Growth.FieldData

open NumberField

variable {K : Type*} [Field K] [NumberField K] (data : FieldData K)

def coeffDen : List K → ℕ
  | [] => 1
  | x :: xs => data.den x * coeffDen xs

theorem coeffDen_pos (xs : List K) : 0 < data.coeffDen xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih => exact Nat.mul_pos (Nat.pos_of_ne_zero (data.positive x)) ih

theorem coeffDen_dvd (xs : List K) {x : K} (hx : x ∈ xs) :
    data.den x ∣ data.coeffDen xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [coeffDen]
    rcases List.mem_cons.mp hx with rfl | h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

theorem coeffDen_integral (xs : List K) {x : K} (hx : x ∈ xs) :
    IsIntegral ℤ ((data.coeffDen xs : K) * x) := by
  obtain ⟨m, hm⟩ := data.coeffDen_dvd xs hx
  rw [hm, Nat.cast_mul, mul_comm _ (m : K), mul_assoc, data.fraction x]
  have integral : IsIntegral ℤ (m : K) := by
    simpa only [RingOfIntegers.coe_eq_algebraMap, map_natCast] using
      (m : 𝓞 K).isIntegral_coe
  exact integral.mul (data.num x).isIntegral_coe

/-- Use precision zero at all embeddings. -/
def coordinateBound (s : Fin data.rank → ℤ) (i : Fin data.rank) : ℕ :=
  ⌈(complexSize (linearInterval s (data.realPart i))
    (linearInterval s (data.imagPart i))).upper 0⌉₊

def numeratorBound (a : 𝓞 K) : ℕ :=
  Finset.univ.sup (data.coordinateBound (data.encode a))

theorem norm_le_numeratorBound (a : 𝓞 K) (σ : K →+* ℂ) :
    ‖σ (a : K)‖ ≤ (data.numeratorBound a : ℝ) := by
  obtain ⟨basis, e, _, encode, re, im⟩ := data.correct
  obtain ⟨i, rfl⟩ := e.surjective σ
  have enclosure := complexSize_encloses (z := e i (a : K))
    (linearInterval_re basis (e i) a (encode a) (re i))
    (linearInterval_im basis (e i) a (encode a) (im i))
  have ceil_bound (q : ℚ) : (q : ℝ) ≤ (⌈q⌉₊ : ℝ) := by
    exact_mod_cast Nat.le_ceil q
  refine (enclosure.bounds 0).2.trans ((ceil_bound _).trans ?_)
  exact Nat.cast_le.mpr (Finset.le_sup (f := data.coordinateBound (data.encode a))
    (Finset.mem_univ i))

def coeffBound : List K → ℕ
  | [] => 0
  | x :: xs => max (data.numeratorBound (data.num x)) (coeffBound xs)

theorem norm_le_coeffBound (xs : List K) {x : K} (hx : x ∈ xs) (σ : K →+* ℂ) :
    ‖σ x‖ ≤ (data.coeffBound xs : ℝ) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [coeffBound]
    rcases List.mem_cons.mp hx with h | h
    · subst y
      refine le_trans ?_ (Nat.cast_le.mpr (le_max_left _ _))
      have bound := data.norm_le_numeratorBound (data.num x) σ
      rw [← data.fraction x, map_mul, map_natCast, norm_mul, Complex.norm_natCast] at bound
      have positive : 1 ≤ (data.den x : ℝ) := by
        exact_mod_cast (show 1 ≤ data.den x from Nat.pos_of_ne_zero (data.positive x))
      exact (le_mul_of_one_le_left (norm_nonneg _) positive).trans bound
    · exact (ih h).trans (Nat.cast_le.mpr (le_max_right _ _))

theorem le_coeffBound (xs : List K) {x : K} (hx : x ∈ xs) (v : InfinitePlace K) :
    v x ≤ (data.coeffBound xs : ℝ) := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact data.norm_le_coeffBound xs hx v.embedding

end Q476.Growth.FieldData
