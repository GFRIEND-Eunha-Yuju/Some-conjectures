import Q474.Decision.Bounds

namespace Q474.Decision.Rational

def rootBound (rel : List Code) : ℕ := sizeAt 1 rel + 1

def valueBound (rel q : List Code) : ℕ := sizeAt (rootBound rel) q + 1

def traceBudget (rel q : List Code) : ℕ :=
  rel.length * commonDen q * valueBound rel q * rootBound rel ^ rel.length

theorem pow_nat_primrec : Primrec₂ (fun a b : ℕ => a ^ b) := by
  have hs : Primrec₂ (fun a : ℕ => fun t : ℕ × ℕ => t.2 * a) :=
    Primrec₂.mk (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  refine (Primrec.nat_rec (Primrec.const 1) hs).of_eq ?_
  intro a b
  induction b with
  | zero => exact (pow_zero a).symm
  | succ b ih =>
    rw [pow_succ]
    exact congrArg (fun z : ℕ => z * a) ih

theorem rootBound_primrec : Primrec rootBound :=
  Primrec.succ.comp (sizeAt_primrec.comp (Primrec.const 1) Primrec.id)

theorem valueBound_primrec : Primrec₂ valueBound :=
  Primrec₂.mk (Primrec.succ.comp
    (sizeAt_primrec.comp (rootBound_primrec.comp Primrec.fst) Primrec.snd))

theorem traceBudget_primrec : Primrec₂ traceBudget := by
  have hl : Primrec (fun z : List Code × List Code => z.1.length) :=
    Primrec.list_length.comp Primrec.fst
  exact Primrec₂.mk (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp hl (commonDen_primrec.comp Primrec.snd))
      (valueBound_primrec.comp Primrec.fst Primrec.snd))
    (pow_nat_primrec.comp (rootBound_primrec.comp Primrec.fst) hl))

theorem valueBound_spec {K : Type*} [Field K] [CharZero K] {a : K}
    {rel : List Code} (hr : Relation a rel) (q : List Code) (σ : K →+* ℂ) :
    ‖σ (eval a q)‖ ≤ (valueBound rel q : ℝ) := by
  rw [eval_map, valueBound, Nat.cast_add, Nat.cast_one]
  exact (eval_norm _ (root_norm hr σ) q).trans (le_add_of_nonneg_right zero_le_one)

end Q474.Decision.Rational
