import Q474.Decision.Fraction
import Q474.Decision.ZeroTest
import Q474.Decision.Stack
import Q474.Decision.FieldSemantics

namespace Q474.Decision.Rational

def fdiv (rel : List Code) (p q : Frac) : Frac :=
  bif zeroAt rel q.1 then fzero else fdivUnchecked p q

theorem fdiv_primrec : Primrec₂ (fun rel (t : Frac × Frac) => fdiv rel t.1 t.2) :=
  Primrec₂.mk (Primrec.cond
    (zeroAt_primrec.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.const fzero)
    (fdivUnchecked_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

def value (rel : List Code) (p : FieldCode.Code) : Frac :=
  (FieldCode.stackRun fgen fzero fone fadd fsub fmul (fdiv rel) fpow p).getD 0 fzero

private theorem ignore_param {A B D : Type} [Primcodable A] [Primcodable B] [Primcodable D]
    {f : A → B → D} (h : Primrec₂ f) :
    Primrec₂ (fun (_ : List Code) (t : A × B) => f t.1 t.2) :=
  Primrec₂.mk (h.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem value_primrec : Primrec₂ value := by
  have h := FieldCode.stackRun_primrec (α := List Code)
    (add := fun _ => fadd) (sub := fun _ => fsub) (mul := fun _ => fmul)
    (div := fdiv) (pw := fun _ => fpow)
    (Primrec.const fgen) (Primrec.const fzero) (Primrec.const fone)
    (ignore_param fadd_primrec) (ignore_param fsub_primrec)
    (ignore_param fmul_primrec) fdiv_primrec (ignore_param fpow_primrec)
  exact Primrec₂.mk ((Primrec.list_getD fzero).comp
    (h.comp Primrec.fst Primrec.snd) (Primrec.const 0))

def codeZero (rel : List Code) (p : FieldCode.Code) : Bool :=
  zeroAt rel (value rel p).1

theorem codeZero_primrec : Primrec₂ codeZero :=
  Primrec₂.mk (zeroAt_primrec.comp Primrec.fst
    (Primrec.fst.comp (value_primrec.comp Primrec.fst Primrec.snd)))

def codeEqual (rel : List Code) (p q : FieldCode.Code) : Bool :=
  codeZero rel (FieldCode.binary 3 p q)

theorem codeEqual_primrec :
    Primrec₂ (fun rel (t : FieldCode.Code × FieldCode.Code) => codeEqual rel t.1 t.2) :=
  Primrec₂.mk (codeZero_primrec.comp Primrec.fst
    (ignore_param (FieldCode.binary_primrec 3) |>.comp Primrec.fst Primrec.snd))

variable {K : Type*} [Field K] [CharZero K] {a x y : K} {rel : List Code}

theorem denotes_fdiv (hr : Relation a rel) {p q : Frac}
    (hx : Denotes a p x) (hy : Denotes a q y) : Denotes a (fdiv rel p q) (x / y) := by
  have hiff := (zeroAt_iff hr q.1).trans hy.zero_iff
  by_cases h : y = 0
  · rw [fdiv, hiff.mpr h, h, div_zero]
    exact denotes_fzero a
  · have hfalse := Bool.eq_false_iff.mpr (mt hiff.mp h)
    rw [fdiv, hfalse]
    exact denotes_fdivUnchecked hx hy h

theorem denotes_value (hr : Relation a rel) {p : FieldCode.Code}
    (hx : FieldCode.Represents a p x) : Denotes a (value rel p) x :=
  FieldCode.stackRun_represents (Denotes a) (denotes_fgen a) (denotes_fzero a)
    (denotes_fone a) (add := fadd) (sub := fsub) (mul := fmul) (div := fdiv rel)
    (pw := fpow) denotes_fadd denotes_fsub denotes_fmul (denotes_fdiv hr) denotes_fpow hx

theorem codeZero_iff (hr : Relation a rel) {p : FieldCode.Code}
    (hx : FieldCode.Represents a p x) : codeZero rel p = true ↔ x = 0 :=
  (zeroAt_iff hr _).trans (denotes_value hr hx).zero_iff

theorem codeEqual_iff (hr : Relation a rel) {p q : FieldCode.Code}
    (hx : FieldCode.Represents a p x) (hy : FieldCode.Represents a q y) :
    codeEqual rel p q = true ↔ x = y :=
  (codeZero_iff hr (hx.sub hy)).trans sub_eq_zero

def seriesZero (rel : List Code) (input : List (List FieldCode.Code × FieldCode.Code))
    (n : ℕ) : Bool := codeZero rel (FieldCode.evalSum input n)

theorem seriesZero_primrec :
    Primrec₂ (fun rel (t : List (List FieldCode.Code × FieldCode.Code) × ℕ) =>
      seriesZero rel t.1 t.2) :=
  Primrec₂.mk (codeZero_primrec.comp Primrec.fst
    (FieldCode.evalSum_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

theorem seriesZero_iff (hr : Relation a rel) {input : List (List FieldCode.Code × FieldCode.Code)}
    {terms : List (List K × K)} (hi : FieldCode.SeriesRepresents a input terms) (n : ℕ) :
    seriesZero rel input n = true ↔ FieldCode.seriesValue terms n = 0 :=
  codeZero_iff hr (FieldCode.evalSum_represents hi n)

end Q474.Decision.Rational
