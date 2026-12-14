import Q476.CurveDilation
import Q476.CurveMobiusData

/-! A finite-target solver in the three genus-zero normal forms. -/

namespace Q476.CurveGenusZero

open Q476.Algo Q476.CurveMobiusData

variable {K : Type*} [Field K] [DecidableEq K]

def unitFiber : Option K → Finset Kˣ
  | none => ∅
  | some x => if h : x ≠ 0 then {Units.mk0 x h} else ∅

theorem unitFiber_iff (t : Option K) (z : Kˣ) :
    z ∈ unitFiber t ↔ some (z : K) = t := by
  cases t with
  | none => simp [unitFiber]
  | some x =>
    by_cases hx : x ≠ 0
    · rw [unitFiber, dif_pos hx, Finset.mem_singleton, Option.some.injEq]
      exact ⟨fun e => congrArg Units.val e, fun e => Units.ext e⟩
    · rw [not_ne_iff.mp hx]
      simp [unitFiber, z.ne_zero]

theorem unitsTarget_iff (targets : Finset (Option K)) (z : Kˣ) :
    z ∈ targets.biUnion unitFiber ↔ some (z : K) ∈ targets := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨t, ht, h⟩
    rw [(unitFiber_iff t z).mp h]
    exact ht
  · exact fun ht => ⟨_, ht, (unitFiber_iff _ z).mpr rfl⟩

theorem scaled_orbit (z a : Kˣ) (n : ℕ) :
    (CurveLinear.scale (a : K))^[n] (some (z : K)) = some ((z * a ^ n : Kˣ) : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [CurveLinear.scale, pow_succ, mul_comm, mul_assoc, mul_left_comm]

def fixedAnswer {u : Option K → Option K} {z : Option K} (same : u z = z)
    (targets : Finset (Option K)) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ u^[n] z ∈ targets} := by
  let answer := CurveApplications.fixed same (fun t => decide (t ∈ targets))
  exact ⟨answer.val, fun n => (answer.property n).trans (by simp)⟩

variable [NumberField K]

def solve (coordinate : K →+ ℚ) (nonzero : coordinate 1 ≠ 0)
    (ltHeight : K → K → Bool)
    (correct : ∀ x y, ltHeight x y = true ↔ Height.logHeight₁ x < Height.logHeight₁ y)
    (form : Form K) (valid : form.Valid) (z : Option K) (targets : Finset (Option K)) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ form.step^[n] z ∈ targets} := by
  cases form with
  | identity => exact fixedAnswer (u := id) (z := z) rfl targets
  | translation =>
    cases z with
    | none => exact fixedAnswer CurveLinear.translate_infinity targets
    | some p => exact CurveApplications.unipotent coordinate nonzero p targets
  | scaling a =>
    change a ≠ 0 ∧ a ≠ 1 at valid
    cases z with
    | none => exact fixedAnswer (CurveLinear.scale_infinity a) targets
    | some p =>
      if hp : p = 0 then
        subst p
        exact fixedAnswer (CurveLinear.scale_zero a) targets
      else
        let answer := CurveDilation.solve ltHeight correct (Units.mk0 p hp)
          (Units.mk0 a valid.1) (targets.biUnion unitFiber)
        refine ⟨answer.val, ?_⟩
        intro n
        refine (answer.property n).trans ?_
        rw [unitsTarget_iff]
        exact Iff.symm (iff_of_eq (congrArg (fun t => t ∈ targets)
          (scaled_orbit (Units.mk0 p hp) (Units.mk0 a valid.1) n)))

def solveRat (form : Form ℚ) (valid : form.Valid) (z : Option ℚ)
    (targets : Finset (Option ℚ)) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ form.step^[n] z ∈ targets} :=
  solve (AddMonoidHom.id ℚ) one_ne_zero CurveDilation.ratLtHeight
    CurveDilation.ratLtHeight_correct form valid z targets

end Q476.CurveGenusZero
