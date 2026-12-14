import Mathlib

/-!
Degree-one maps on a genus-zero curve after a change of coordinates.
In the projective line model `Option K`, `none` is the point at infinity.
The finite search for translations uses a rational additive coordinate and
decidable equality in the field. The coordinate need not be injective.
-/

namespace Q476.CurveLinear

/-- A fixed starting point gives every time or no time. -/
theorem fixed_hit_set {X : Type*} [DecidableEq X] {f : X → X} {x : X}
    (fixed : f x = x) (targets : Finset X) :
    {n : ℕ | f^[n] x ∈ targets} = if x ∈ targets then Set.univ else ∅ := by
  ext n
  by_cases h : x ∈ targets <;> simp [h, Function.iterate_fixed fixed]

variable {K : Type*} [Field K]

def translate (point : Option K) : Option K :=
  point.map (fun z => z + 1)

def scale (a : K) (point : Option K) : Option K :=
  point.map (fun z => a * z)

theorem translate_infinity : translate (none : Option K) = none := rfl

theorem scale_infinity (a : K) : scale a none = none := rfl

theorem scale_zero (a : K) : scale a (some 0) = some 0 := by
  simp [scale]

theorem translate_iterate_some (start : K) (n : ℕ) :
    translate^[n] (some start) = some (start + (n : K)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [translate, Nat.cast_succ, add_assoc]

theorem translate_hit_iff (start target : K) (n : ℕ) :
    translate^[n] (some start) = some target ↔ target - start = (n : K) := by
  rw [translate_iterate_some, Option.some.injEq, sub_eq_iff_eq_add, add_comm (n : K)]
  exact eq_comm

theorem translate_injective [CharZero K] (start : K) :
    Function.Injective (fun n : ℕ => translate^[n] (some start)) := by
  intro m n h
  change translate^[m] (some start) = translate^[n] (some start) at h
  rw [translate_iterate_some, translate_iterate_some, Option.some.injEq] at h
  exact Nat.cast_injective (add_left_cancel h)

/-- The value at infinity is a dummy candidate. All candidates undergo an
exact test on the affine orbit, including the candidate zero. -/
def candidate (coordinate : K →+ ℚ) (start : K) (target : Option K) : ℕ :=
  (coordinate (target.getD start - start) / coordinate 1).num.toNat

theorem candidate_on_orbit (coordinate : K →+ ℚ) (nonzero : coordinate 1 ≠ 0)
    (start : K) (n : ℕ) :
    candidate coordinate start (some (start + (n : K))) = n := by
  have cast_value : coordinate (n : K) = (n : ℚ) * coordinate 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, map_add, ih, Nat.cast_succ, add_mul, one_mul]
  change (coordinate (start + (n : K) - start) / coordinate 1).num.toNat = n
  rw [add_sub_cancel_left, cast_value, mul_div_cancel_right₀ _ nonzero,
    Rat.num_natCast, Int.toNat_natCast]

/-- For any number field the trace provides a coordinate nonzero at one.
The search itself can instead use a supplied basis coordinate. -/
theorem trace_coordinate_ne_zero [Algebra ℚ K] [FiniteDimensional ℚ K] :
    (Algebra.trace ℚ K).toAddMonoidHom 1 ≠ 0 := by
  change Algebra.trace ℚ K 1 ≠ 0
  have h := Algebra.trace_algebraMap (R := ℚ) (S := K) (1 : ℚ)
  rw [map_one, nsmul_eq_mul, mul_one] at h
  rw [h]
  exact Nat.cast_ne_zero.mpr
    ((Module.finrank_pos_iff_of_free ℚ K).mpr inferInstance).ne'

variable [DecidableEq K]

/-- Compute one candidate per target and discard all false positives. -/
def hitTimes (coordinate : K →+ ℚ) (start : K) (targets : Finset (Option K)) :
    Finset ℕ :=
  (targets.image (candidate coordinate start)).filter
    (fun n => some (start + (n : K)) ∈ targets)

theorem hitTimes_card_le (coordinate : K →+ ℚ) (start : K)
    (targets : Finset (Option K)) :
    (hitTimes coordinate start targets).card ≤ targets.card := by
  unfold hitTimes
  exact (Finset.card_filter_le _ _).trans Finset.card_image_le

theorem mem_hitTimes_iff (coordinate : K →+ ℚ) (nonzero : coordinate 1 ≠ 0)
    (start : K) (targets : Finset (Option K)) (n : ℕ) :
    n ∈ hitTimes coordinate start targets ↔ translate^[n] (some start) ∈ targets := by
  rw [translate_iterate_some, hitTimes, Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨Finset.mem_image.mpr ⟨_, h, candidate_on_orbit coordinate nonzero start n⟩, h⟩

theorem translate_hit_set (coordinate : K →+ ℚ) (nonzero : coordinate 1 ≠ 0)
    (start : K) (targets : Finset (Option K)) :
    {n : ℕ | translate^[n] (some start) ∈ targets} =
      (hitTimes coordinate start targets : Set ℕ) := by
  ext n
  exact (mem_hitTimes_iff coordinate nonzero start targets n).symm

end Q476.CurveLinear
