import Q474.Decision.RationalLists

/-! Fractions in a specified primitive element. A proof of `Denotes` includes
the nonvanishing of the evaluated denominator. -/
namespace Q474.Decision.Rational

abbrev Frac := List Code × List Code

variable {K : Type*} [Field K] [CharZero K]

def Denotes (a : K) (p : Frac) (x : K) : Prop :=
  eval a p.2 ≠ 0 ∧ eval a p.1 = x * eval a p.2

def fzero : Frac := ([], [one])
def fone : Frac := ([one], [one])
def fgen : Frac := ([zero, one], [one])

def fadd (p q : Frac) : Frac :=
  (ladd (lmul p.1 q.2) (lmul q.1 p.2), lmul p.2 q.2)

def fsub (p q : Frac) : Frac :=
  (lsub (lmul p.1 q.2) (lmul q.1 p.2), lmul p.2 q.2)

def fmul (p q : Frac) : Frac := (lmul p.1 q.1, lmul p.2 q.2)

def fpow (p : Frac) (n : ℕ) : Frac :=
  Nat.rec (motive := fun _ => Frac) fone (fun _ s => fmul s p) n

/-- The caller handles a zero divisor before using this formula. -/
def fdivUnchecked (p q : Frac) : Frac := fmul p (q.2, q.1)

private theorem cross_primrec {g : List Code → List Code → List Code} (hg : Primrec₂ g) :
    Primrec₂ (fun p q : Frac =>
      (g (lmul p.1 q.2) (lmul q.1 p.2), lmul p.2 q.2)) :=
  Primrec₂.mk ((hg.comp
    (lmul_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (lmul_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))).pair
    (lmul_primrec.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))

theorem fadd_primrec : Primrec₂ fadd := cross_primrec ladd_primrec
theorem fsub_primrec : Primrec₂ fsub := cross_primrec lsub_primrec

theorem fmul_primrec : Primrec₂ fmul :=
  Primrec₂.mk ((lmul_primrec.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.fst.comp Primrec.snd)).pair
    (lmul_primrec.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))

theorem fpow_primrec : Primrec₂ fpow := by
  have hs : Primrec₂ (fun (p : Frac) (t : ℕ × Frac) => fmul t.2 p) :=
    Primrec₂.mk (fmul_primrec.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  exact Primrec.nat_rec (Primrec.const fone) hs

theorem fdivUnchecked_primrec : Primrec₂ fdivUnchecked :=
  Primrec₂.mk (fmul_primrec.comp Primrec.fst
    ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd)))

theorem denotes_fzero (a : K) : Denotes a fzero 0 := by simp [Denotes, fzero]
theorem denotes_fone (a : K) : Denotes a fone 1 := by simp [Denotes, fone]
theorem denotes_fgen (a : K) : Denotes a fgen a := by simp [Denotes, fgen]

variable {a x y : K} {p q : Frac}

omit [CharZero K] in
theorem Denotes.unique (hx : Denotes a p x) (hy : Denotes a p y) : x = y :=
  mul_right_cancel₀ hx.1 (hx.2.symm.trans hy.2)

omit [CharZero K] in
theorem Denotes.zero_iff (hx : Denotes a p x) : eval a p.1 = 0 ↔ x = 0 := by
  rw [hx.2, mul_eq_zero, or_iff_left hx.1]

theorem denotes_fadd (hx : Denotes a p x) (hy : Denotes a q y) :
    Denotes a (fadd p q) (x + y) := by
  simp only [Denotes, fadd, eval_ladd, eval_lmul, hx.2, hy.2]
  exact ⟨mul_ne_zero hx.1 hy.1, by ring⟩

theorem denotes_fsub (hx : Denotes a p x) (hy : Denotes a q y) :
    Denotes a (fsub p q) (x - y) := by
  simp only [Denotes, fsub, eval_lsub, eval_lmul, hx.2, hy.2]
  exact ⟨mul_ne_zero hx.1 hy.1, by ring⟩

theorem denotes_fmul (hx : Denotes a p x) (hy : Denotes a q y) :
    Denotes a (fmul p q) (x * y) := by
  simp only [Denotes, fmul, eval_lmul, hx.2, hy.2]
  exact ⟨mul_ne_zero hx.1 hy.1, by ring⟩

theorem denotes_fpow (hx : Denotes a p x) (n : ℕ) :
    Denotes a (fpow p n) (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact denotes_fone a
  | succ n ih =>
    rw [pow_succ]
    exact denotes_fmul ih hx

theorem denotes_fdivUnchecked (hx : Denotes a p x) (hy : Denotes a q y) (hne : y ≠ 0) :
    Denotes a (fdivUnchecked p q) (x / y) := by
  rw [div_eq_mul_inv]
  refine denotes_fmul hx (q := (q.2, q.1)) ?_
  exact ⟨mt hy.zero_iff.mp hne, by
    change eval a q.2 = y⁻¹ * eval a q.1
    rw [hy.2, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]⟩

end Q474.Decision.Rational
