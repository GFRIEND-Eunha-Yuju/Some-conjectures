import Q474.Decision.LocalTable
import Q474.Decision.TraceBudget
import Mathlib.Data.Nat.Factorial.Basic

namespace Q474.Decision

def stateBound (D degree terms : ℕ) : ℕ := (D ^ degree) ^ (terms + 1)

theorem stateBound_primrec :
    Primrec (fun z : ℕ × ℕ × ℕ => stateBound z.1 z.2.1 z.2.2) :=
  Rational.pow_nat_primrec.comp
    (Rational.pow_nat_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))

theorem factorial_primrec : Primrec Nat.factorial := by
  have h : Primrec₂ (fun (n s : ℕ) => n.succ * s) :=
    Primrec₂.mk (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
  refine (Primrec.nat_rec₁ 1 h).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.factorial_succ]
    exact congrArg (fun j => n.succ * j) ih

theorem stateTable_factorial {α : Type*} [Fintype α] [DecidableEq α]
    (step : α → α) (start : α) (test : α → Bool)
    {m N : ℕ} (hN : Fintype.card α ≤ N) (hm : N ≤ m) :
    (stateTable step start test).accept (m + N.factorial) =
      (stateTable step start test).accept m := by
  have h := (findCycle_bound step start).trans hN
  have hc := ((Nat.le_add_right _ _).trans h).trans hm
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (findCycle_pos step start)
    ((Nat.le_add_left _ _).trans h)
  rw [stateTable_correct, stateTable_correct, hk]
  exact congrArg test (repeat_period (f := fun j => step^[j] start)
    (findCycle_spec step start) hc k)

theorem residueTable_factorial {R ι : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    [Fintype ι] [DecidableEq ι] (coeff : ι → List R) (base : ι → R)
    {m D degree : ℕ} (hcard : Fintype.card R = D ^ degree)
    (hm : stateBound D degree (Fintype.card ι) ≤ m) :
    (residueTable coeff base).accept (m + (stateBound D degree (Fintype.card ι)).factorial) =
      (residueTable coeff base).accept m := by
  refine stateTable_factorial _ _ _ ?_ hm
  rw [Fintype.card_prod, Fintype.card_fun, hcard, stateBound, pow_succ']

end Q474.Decision
