import Q474.Decision.FieldDecide

namespace Q474.Decision.Rational

def listPower (p : List Code) (d : ℕ) : List Code :=
  Nat.rec (motive := fun _ => List Code) [one] (fun _ prev => lmul prev p) d

theorem listPower_primrec : Primrec₂ listPower := by
  have hs : Primrec₂ (fun (p : List Code) (t : ℕ × List Code) => lmul t.2 p) :=
    Primrec₂.mk (lmul_primrec.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  exact Primrec.nat_rec (Primrec.const [one]) hs

/-- For y=u/v and d positive, test u*v^(d-1) instead of y. -/
def target (p : Frac) (d : ℕ) : List Code := lmul p.1 (listPower p.2 (d - 1))

theorem target_primrec : Primrec₂ target :=
  Primrec₂.mk (lmul_primrec.comp (Primrec.fst.comp Primrec.fst)
    (listPower_primrec.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))))

def powerTarget (rel : List Code) (p : FieldCode.Code) (d : ℕ) : List Code :=
  reduce rel (target (value rel p) d)

theorem powerTarget_primrec :
    Primrec₂ (fun rel (u : FieldCode.Code × ℕ) => powerTarget rel u.1 u.2) :=
  Primrec₂.mk (reduce_primrec.comp Primrec.fst
    (target_primrec.comp (value_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)))

variable {K : Type*} [Field K] [CharZero K]

theorem eval_listPower (a : K) (p : List Code) (d : ℕ) :
    eval a (listPower p d) = eval a p ^ d := by
  induction d with
  | zero => change eval a [one] = _; simp
  | succ d ih =>
    change eval a (lmul (listPower p d) p) = _
    rw [eval_lmul, ih, pow_succ]

theorem target_iff {a y : K} {p : Frac} (hp : Denotes a p y) {d : ℕ} (hd : 0 < d) :
    (∃ x : K, x ^ d = eval a (target p d)) ↔ ∃ x : K, x ^ d = y := by
  have he : eval a (target p d) = y * eval a p.2 ^ d := by
    rw [target, eval_lmul, eval_listPower, hp.2, mul_assoc, ← pow_succ', Nat.sub_add_cancel hd]
  rw [he]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x / eval a p.2, by rw [div_pow, hx, mul_div_cancel_right₀ _ (pow_ne_zero _ hp.1)]⟩
  · rintro ⟨x, hx⟩
    exact ⟨x * eval a p.2, by rw [mul_pow, hx]⟩

theorem powerTarget_iff {a y : K} {rel : List Code} (hr : Relation a rel)
    {p : FieldCode.Code} (hy : FieldCode.Represents a p y) {d : ℕ} (hd : 0 < d) :
    (∃ x : K, x ^ d = eval a (powerTarget rel p d)) ↔ ∃ x : K, x ^ d = y := by
  rw [powerTarget, eval_reduce a rel hr.2]
  exact target_iff (denotes_value hr hy) hd

/-- Test a candidate expression against an explicitly supplied target. -/
def checkPower (rel q : List Code) (d : ℕ) (p : FieldCode.Code) : Bool :=
  zeroAt rel (fsub (fpow (value rel p) d) (q, [one])).1

theorem checkPower_primrec :
    Primrec₂ (fun (z : List Code × List Code × ℕ) p => checkPower z.1 z.2.1 z.2.2 p) := by
  have hr : Primrec (fun z : (List Code × List Code × ℕ) × FieldCode.Code => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have htail : Primrec (fun z : (List Code × List Code × ℕ) × FieldCode.Code => z.1.2) :=
    Primrec.snd.comp Primrec.fst
  exact Primrec₂.mk (zeroAt_primrec.comp hr (Primrec.fst.comp (fsub_primrec.comp
    (fpow_primrec.comp (value_primrec.comp hr Primrec.snd) (Primrec.snd.comp htail))
    ((Primrec.fst.comp htail).pair (Primrec.const [one])))))

theorem checkPower_iff {a x : K} {rel : List Code} (hr : Relation a rel)
    (q : List Code) (d : ℕ) {p : FieldCode.Code} (hx : FieldCode.Represents a p x) :
    checkPower rel q d p = true ↔ x ^ d = eval a q := by
  have hq : Denotes a (q, [one]) (eval a q) := by simp [Denotes]
  have h := denotes_fsub (denotes_fpow (denotes_value hr hx) d) hq
  exact (zeroAt_iff hr _).trans (h.zero_iff.trans sub_eq_zero)

end Q474.Decision.Rational
