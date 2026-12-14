import Q476.CurveHeightCompare

/-!
# Pulling affine models back through a finite-fiber projection

The affine law and the target test are required only on the forward orbit.
Every accepted candidate is tested upstairs, even when projected values
coincide. No choice of an inverse to the projection is needed.
-/

namespace Q476.CurveProjectedHeightModel

open Q476.CurveModels

variable {X Y : Type*}

theorem finite_preimage (p : X → Y) (fibers : ∀ y, Set.Finite {x | p x = y})
    {s : Set Y} (small : s.Finite) : (p ⁻¹' s).Finite := by
  refine (small.biUnion fun y _ => fibers y).subset ?_
  intro x hx
  exact Set.mem_iUnion.mpr ⟨p x, Set.mem_iUnion.mpr ⟨hx, rfl⟩⟩

/-- Projected hits may include false positives. The height bound only
needs the implication from an actual hit to a projected hit. -/
theorem pullback {x : ℕ → X} {y : ℕ → Y} {hit : X → Bool} {test : Y → Bool}
    {above : ℕ → Bool} (p : X → Y) (fibers : ∀ z, Set.Finite {P | p P = z})
    (orbit : ∀ n, p (x n) = y n)
    (members : ∀ n, hit (x n) = true → test (y n) = true)
    (e : HeightEvidence y test above) : HeightEvidence x hit above := by
  obtain ⟨h, C, T, small, bounded, compareHeight, threshold, growth⟩ := e
  refine ⟨fun P => h (p P), C, T, fun B => finite_preimage p fibers (small B),
    ?_, ?_, threshold, ?_⟩
  · intro n hn
    simpa only [orbit n] using bounded n (members n hn)
  · intro n
    simpa only [orbit n] using compareHeight n
  · simpa only [orbit] using growth

variable {K : Type*} [Field K] [DecidableEq K]

/-- Fill in the two exceptional points to give a total function. -/
def shiftedUnit (center : K) : Option K → Kˣ
  | none => 1
  | some z => if h : z - center ≠ 0 then Units.mk0 _ h else 1

theorem shifted_fibers (t : X → Option K) (fibers : ∀ z, Set.Finite {P | t P = z})
    (center : K) (w : Kˣ) : Set.Finite {P | shiftedUnit center (t P) = w} := by
  refine (((fibers none).union (fibers (some center))).union
    (fibers (some ((w : K) + center)))).subset ?_
  intro P eq
  change shiftedUnit center (t P) = w at eq
  cases h : t P with
  | none => exact Or.inl (Or.inl h)
  | some z =>
    by_cases hz : z - center ≠ 0
    · rw [h, shiftedUnit, dif_pos hz] at eq
      have val : z - center = (w : K) := congrArg Units.val eq
      exact Or.inr (h.trans (congrArg some (sub_eq_iff_eq_add.mp val)))
    · exact Or.inl (Or.inr (h.trans (congrArg some (sub_eq_zero.mp (not_ne_iff.mp hz)))))

variable [NumberField K]

/-- A constant projection can lie above a nonconstant orbit. A constant
height on this orbit disables escape, leaving just the repeat test on X. -/
def fixedProjection (u : X → X) (Q : X) (hit : X → Bool)
    (t : X → Option K) (fibers : ∀ z, Set.Finite {P | t P = z})
    (fixed : ∀ n : ℕ, t (u^[n] Q) = t Q) : Model u Q hit := by
  refine .height (fun _ => false) ?_
  let h := fun P => CurveDilation.height (shiftedUnit 0 (t P))
  have constant (n : ℕ) : h (u^[n] Q) = h Q := by
    unfold h
    rw [fixed n]
  refine ⟨h, h Q / 2, h Q, ?_, ?_, ?_, ?_, Or.inl ?_⟩
  · intro B
    exact finite_preimage (fun P => shiftedUnit 0 (t P)) (shifted_fibers t fibers 0)
      (CurveDilation.northcott B)
  · exact fun n _ => (constant n).le
  · intro n
    simp [constant n]
  · linarith
  · intro n
    rw [constant n, constant (n + 1)]
    linarith

/-- A unit-valued projection and a finite list of projected targets suffice. -/
def units (u : X → X) (Q : X) (hit : X → Bool) (target : Finset Kˣ)
    (p : X → Kˣ) (z₀ α : Kˣ) (fibers : ∀ z, Set.Finite {P | p P = z})
    (orbit : ∀ n : ℕ, p (u^[n] Q) = z₀ * α ^ n)
    (members : ∀ n : ℕ, hit (u^[n] Q) = true → p (u^[n] Q) ∈ target)
    (code : Kˣ → ℕ) (accurate : CurveHeightCompare.Accurate code) : Model u Q hit := by
  refine .height (CurveHeightCompare.test code z₀ α target)
    (pullback p fibers orbit ?_ (CurveHeightCompare.evidence code accurate z₀ α target))
  intro n hn
  exact decide_eq_true ((orbit n) ▸ members n hn)

omit [NumberField K] [DecidableEq K] in
theorem constant_orbit (u : X → X) (Q : X) (t : X → Option K) (a b : K)
    (law : ∀ n : ℕ, t (u (u^[n] Q)) = (t (u^[n] Q)).map (fun z => a * z + b))
    (fixed : (t Q).map (fun z => a * z + b) = t Q) :
    ∀ n : ℕ, t (u^[n] Q) = t Q := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', law n, ih, fixed]

omit [NumberField K] in
theorem scaled_orbit (u : X → X) (Q : X) (t : X → Option K) (a b : K)
    (ha : a ≠ 0) (law : ∀ n : ℕ, t (u (u^[n] Q)) =
      (t (u^[n] Q)).map (fun z => a * z + b))
    (start center : K) (initial : t Q = some start)
    (fixed : a * center + b = center) (away : start - center ≠ 0) (n : ℕ) :
    shiftedUnit center (t (u^[n] Q)) = Units.mk0 _ away * (Units.mk0 _ ha) ^ n := by
  have orbit : t (u^[n] Q) = some ((start - center) * a ^ n + center) := by
    induction n with
    | zero => simp [initial]
    | succ n ih =>
      rw [Function.iterate_succ_apply', law n, ih, Option.map_some, mul_add,
        add_assoc, fixed, pow_succ]
      congr 1
      ring
  rw [orbit, shiftedUnit, dif_pos (by
    rw [add_sub_cancel_right]
    exact mul_ne_zero away (pow_ne_zero n ha))]
  apply Units.ext
  exact add_sub_cancel_right _ _

def translation (u : X → X) (Q : X) (hit : X → Bool) (target : Finset (Option K))
    (t : X → Option K) (start b : K) (initial : t Q = some start) (hb : b ≠ 0)
    (law : ∀ n : ℕ, t (u (u^[n] Q)) = (t (u^[n] Q)).map (fun z => z + b))
    (members : ∀ n : ℕ, hit (u^[n] Q) = true → t (u^[n] Q) ∈ target)
    (coordinate : K →+ ℚ) (nonzero : coordinate 1 ≠ 0) : Model u Q hit := by
  let read := fun z : Option K => coordinate ((z.getD start - start) / b) / coordinate 1
  refine .line (fun P => read (t P)) ((target.image read).sort (· ≤ ·)) ?_ ?_ ?_
  · simp [read, initial]
  · intro n
    have finite : ∃ z, t (u^[n] Q) = some z := by
      induction n with
      | zero => exact ⟨start, initial⟩
      | succ n ih =>
        obtain ⟨z, hz⟩ := ih
        exact ⟨z + b, by rw [Function.iterate_succ_apply', law n, hz, Option.map_some]⟩
    obtain ⟨z, hz⟩ := finite
    rw [law n, hz]
    change coordinate ((z + b - start) / b) / coordinate 1 =
      coordinate ((z - start) / b) / coordinate 1 + 1
    rw [show z + b - start = z - start + b by ring, add_div, div_self hb,
      map_add, add_div, div_self nonzero]
  · intro n hn
    simpa only [Finset.mem_sort] using Finset.mem_image_of_mem read (members n hn)

/-- Construct a model from the affine action on projected values.
No proof of injectivity or enumeration of a fiber is needed. -/
def affine (u : X → X) (Q : X) (hit : X → Bool) (target : Finset (Option K))
    (t : X → Option K) (a b : K) (ha : a ≠ 0)
    (fibers : ∀ z, Set.Finite {P | t P = z})
    (law : ∀ n : ℕ, t (u (u^[n] Q)) = (t (u^[n] Q)).map (fun z => a * z + b))
    (members : ∀ n : ℕ, hit (u^[n] Q) = true → t (u^[n] Q) ∈ target)
    (coordinate : K →+ ℚ) (nonzero : coordinate 1 ≠ 0)
    (code : Kˣ → ℕ) (accurate : CurveHeightCompare.Accurate code) : Model u Q hit := by
  cases initial : t Q with
  | none =>
    exact fixedProjection u Q hit t fibers (constant_orbit u Q t a b law (by simp [initial]))
  | some start =>
    if one : a = 1 then
      if zero : b = 0 then
        exact fixedProjection u Q hit t fibers
          (constant_orbit u Q t a b law (by simp [initial, one, zero]))
      else
        exact translation u Q hit target t start b initial zero
          (by simpa only [one, one_mul] using law) members coordinate nonzero
    else
      let center := b / (1 - a)
      have fixed : a * center + b = center := by
        have denominator : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm one)
        unfold center
        field_simp
        ring
      if away : start - center ≠ 0 then
        exact units u Q hit (target.image (shiftedUnit center))
          (fun P => shiftedUnit center (t P)) (Units.mk0 _ away) (Units.mk0 _ ha)
          (shifted_fibers t fibers center)
          (scaled_orbit u Q t a b ha law start center initial fixed away)
          (fun n hn => Finset.mem_image_of_mem _ (members n hn)) code accurate
      else
        have eq := sub_eq_zero.mp (not_ne_iff.mp away)
        exact fixedProjection u Q hit t fibers
          (constant_orbit u Q t a b law (by simp [initial, eq, fixed]))

end Q476.CurveProjectedHeightModel
