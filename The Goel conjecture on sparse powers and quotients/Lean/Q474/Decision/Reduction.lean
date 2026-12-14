import Q474.Decision.RationalLists

namespace Q474.Decision.Rational

/-- Reduce one Horner step by replacing the single possible top power. -/
def reduceCons (rel : List Code) (c : Code) (acc : List Code) : List Code :=
  ladd ((c :: acc).take rel.length)
    (lscale ((c :: acc).getD rel.length zero) rel)

def reduce (rel p : List Code) : List Code := p.foldr (reduceCons rel) []

theorem reduce_primrec : Primrec₂ reduce := by
  have hh : Primrec (fun z : (List Code × List Code) × Code × List Code =>
      (z.2.1 :: z.2.2)) :=
    Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hr : Primrec (fun z : (List Code × List Code) × Code × List Code => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hl := Primrec.list_length.comp hr
  have hs : Primrec₂ (fun (z : List Code × List Code) (t : Code × List Code) =>
      reduceCons z.1 t.1 t.2) :=
    Primrec₂.mk (ladd_primrec.comp (Primrec.list_take.comp hl hh)
      (lscale_primrec.comp ((Primrec.list_getD zero).comp hh hl) hr))
  exact Primrec₂.mk (Primrec.list_foldr Primrec.snd (Primrec.const []) hs)

theorem reduce_length (rel p : List Code) : (reduce rel p).length ≤ rel.length := by
  cases p with
  | nil => exact Nat.zero_le _
  | cons c cs =>
    change (reduceCons rel c (reduce rel cs)).length ≤ _
    unfold reduceCons
    exact le_trans (length_ladd _ _)
      (max_le (by simp [List.length_take]) (length_lscale _ _))

variable {K : Type*} [Field K] [CharZero K]

private theorem eval_take_step (a : K) (n : ℕ) (p : List Code) (h : p.length ≤ n + 1) :
    eval a p = eval a (p.take n) + (decode (p.getD n zero) : K) * a ^ n := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => simp [eval, horner, List.getD]
    | cons c cs =>
      have hz : cs = [] := by simpa using h
      subst cs
      simp [eval, horner, List.getD]
  | succ n ih =>
    cases p with
    | nil => simp [eval, horner, List.getD]
    | cons c cs =>
      have hc : cs.length ≤ n + 1 := Nat.le_of_succ_le_succ h
      have ht : (c :: cs).getD (n+1) zero = cs.getD n zero := by simp [List.getD]
      have hcons (l : List Code) : eval a (c :: l) = (decode c : K) + a * eval a l := rfl
      rw [ht, List.take_succ_cons, hcons, hcons, ih cs hc, pow_succ]
      ring

theorem eval_reduce (a : K) (rel : List Code) (hrel : a ^ rel.length = eval a rel)
    (p : List Code) : eval a (reduce rel p) = eval a p := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    change eval a (reduceCons rel c (reduce rel cs)) = _
    have h := eval_take_step a rel.length (c :: reduce rel cs)
      (Nat.succ_le_succ (reduce_length rel cs))
    rw [hrel] at h
    unfold reduceCons
    rw [eval_ladd, eval_lscale, ← h]
    change (decode c : K) + a * eval a (reduce rel cs) = (decode c : K) + a * eval a cs
    rw [ih]

end Q474.Decision.Rational
