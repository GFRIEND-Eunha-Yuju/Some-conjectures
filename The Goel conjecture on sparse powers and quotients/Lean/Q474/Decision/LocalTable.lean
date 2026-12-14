import Q474.Decision.Clearing
import Q474.Decision.Cycle
import Q474.Decision.Periodic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

namespace Q474.Decision

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Compile a deterministic finite-state test to one finite table. -/
def stateTable (step : α → α) (start : α) (test : α → Bool) : PeriodicTable :=
  let pair := findCycle step start
  tabulate pair.1 pair.2 (fun n => test ((step^[n]) start))

theorem stateTable_pos (step : α → α) (start : α) (test : α → Bool) :
    0 < (stateTable step start test).period :=
  findCycle_pos step start

theorem stateTable_correct (step : α → α) (start : α) (test : α → Bool) (n : ℕ) :
    (stateTable step start test).accept n = test ((step^[n]) start) := by
  refine tabulate_correct (test := fun m => test ((step^[m]) start))
    (c := (findCycle step start).1) (findCycle_pos step start) ?_ n
  intro m hm
  exact congrArg test (findCycle_spec step start m hm)

variable {S ι : Type*} [CommRing S] [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]

/-- Executable on the reduced lists and bases. -/
def residueTable (coeff : ι → List S) (base : ι → S) : PeriodicTable :=
  stateTable (residueStep base) (residueInitial S ι) (residueTest coeff)

theorem residueTable_pos (coeff : ι → List S) (base : ι → S) :
    0 < (residueTable coeff base).period :=
  stateTable_pos (residueStep base) (residueInitial S ι) (residueTest coeff)

theorem residueTable_accept (coeff : ι → List S) (base : ι → S) (n : ℕ) :
    (residueTable coeff base).accept n = true ↔ expSum coeff base n = 0 := by
  simp only [residueTable, stateTable_correct, residueStep_iterate, residueTest,
    decide_eq_true_eq, residueSum, expSum]

theorem residueTable_integral {R K : Type*} [CommRing R] [Field K]
    (embed : R →+* K) (inj : Function.Injective embed) (d : R) (hd : d ≠ 0)
    [Fintype (R ⧸ Ideal.span {d})] [DecidableEq (R ⧸ Ideal.span {d})]
    (coeff : ι → List R) (base : ι → R) (n : ℕ) :
    let f := Ideal.Quotient.mk (Ideal.span {d})
    (residueTable (fun i => (coeff i).map f) (fun i => f (base i))).accept n = true ↔
      ∃ x : R, embed x = embed (expSum coeff base n) / embed d := by
  dsimp only
  rw [residueTable, stateTable_correct]
  exact cleared_sum_correct embed inj d hd coeff base n

end Q474.Decision
