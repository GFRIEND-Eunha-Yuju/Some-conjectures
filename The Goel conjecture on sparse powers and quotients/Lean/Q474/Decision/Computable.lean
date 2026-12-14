import Q474.Decision.Periodic
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Partrec
import Mathlib.Data.Finset.Sort

namespace Q474.Decision

/-- Cut, period, early indices, and absolute residues. -/
abbrev PeriodicCode := ℕ × ℕ × List ℕ × List ℕ

def codeMem (t : PeriodicCode) (n : ℕ) : Prop :=
  if n < t.1 then n ∈ t.2.2.1 else n % t.2.1 ∈ t.2.2.2

private theorem listMem_primrec : PrimrecRel (fun (l : List ℕ) (n : ℕ) => n ∈ l) := by
  have heq : PrimrecRel (@Eq ℕ) := Primrec.eq
  exact heq.exists_mem_list.of_eq fun l n => by simp

/-- Both the code and the index vary freely. -/
theorem codeMem_primrec :
    PrimrecPred (fun z : PeriodicCode × ℕ => codeMem z.1 z.2) := by
  have hc : Primrec (fun z : PeriodicCode × ℕ => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hp : Primrec (fun z : PeriodicCode × ℕ => z.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hl : Primrec (fun z : PeriodicCode × ℕ => z.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hcut := Primrec.nat_lt.comp Primrec.snd hc
  have hearly := listMem_primrec.comp (Primrec.fst.comp hl) Primrec.snd
  have hlate := listMem_primrec.comp (Primrec.snd.comp hl) (Primrec.nat_mod.comp Primrec.snd hp)
  refine ((hcut.and hearly).or (hcut.not.and hlate)).of_eq ?_
  intro z
  by_cases h : z.2 < z.1.1 <;> simp [codeMem, h]

theorem codeMem_primrec_fixed (t : PeriodicCode) : PrimrecPred (codeMem t) :=
  codeMem_primrec.comp ((Primrec.const t).pair Primrec.id)

instance (t : PeriodicCode) (n : ℕ) : Decidable (codeMem t n) := by
  unfold codeMem
  split <;> infer_instance

theorem decide_codeMem_primrec :
    Primrec₂ (fun (t : PeriodicCode) (n : ℕ) => decide (codeMem t n)) :=
  Primrec₂.mk (PrimrecPred.decide codeMem_primrec)

/-- At period zero the remainder is the original index, so keep all residues. -/
def PeriodicTable.toCode (t : PeriodicTable) : PeriodicCode :=
  (t.cut, t.period, (List.range t.cut).filter (fun n => decide (n ∈ t.early)),
    if t.period = 0 then t.residues.sort (· ≤ ·)
    else (List.range t.period).filter (fun r => decide (r ∈ t.residues)))

theorem PeriodicTable.codeMem_iff (t : PeriodicTable) (n : ℕ) :
    codeMem t.toCode n ↔ t.accept n = true := by
  by_cases hn : n < t.cut
  · simp [codeMem, toCode, accept, hn]
  by_cases hp : t.period = 0
  · simp [codeMem, toCode, accept, hn, hp, Finset.mem_sort]
  · simp [codeMem, toCode, accept, hn, hp, Nat.mod_lt n (Nat.pos_of_ne_zero hp)]

theorem PeriodicTable.accept_primrec (t : PeriodicTable) :
    PrimrecPred (fun n => t.accept n = true) :=
  (codeMem_primrec_fixed t.toCode).of_eq t.codeMem_iff

/-- The finite lists use the same samples as the finite-set table. -/
def tabulateCode (cut period : ℕ) (test : ℕ → Bool) : PeriodicCode :=
  (cut, period, (List.range cut).filter test,
    (List.range period).filter fun r => test (r + period * cut))

theorem tabulateCode_iff (c p : ℕ) (test : ℕ → Bool) (n : ℕ) :
    codeMem (tabulateCode c p test) n ↔ (tabulate c p test).accept n = true := by
  by_cases hn : n < c <;>
    simp [codeMem, tabulateCode, tabulate, PeriodicTable.accept, hn]

theorem tabulateCode_correct {test : ℕ → Bool} {c p : ℕ} (hp : 0 < p)
    (step : ∀ n, c ≤ n → test (n + p) = test n) (n : ℕ) :
    codeMem (tabulateCode c p test) n ↔ test n = true := by
  rw [tabulateCode_iff, tabulate_correct hp step]

section Uniform

variable {α : Type*} [Primcodable α]

private theorem computable_filter_range {bound : α → ℕ} {test : α → ℕ → Bool}
    (hb : Computable bound) (ht : Computable₂ test) :
    Computable (fun x => (List.range (bound x)).filter (test x)) := by
  let extend (x : α) (z : ℕ × List ℕ) :=
    bif test x z.1 then z.2 ++ [z.1] else z.2
  have he : Computable₂ extend := by
    have hi : Computable (fun z : α × ℕ × List ℕ => z.2.1) :=
      Computable.fst.comp Computable.snd
    have hl : Computable (fun z : α × ℕ × List ℕ => z.2.2) :=
      Computable.snd.comp Computable.snd
    exact Computable₂.mk (Computable.cond (ht.comp Computable.fst hi)
      (Primrec.list_concat.to_comp.comp hl hi) hl)
  refine (Computable.nat_rec hb (Computable.const ([] : List ℕ)) he).of_eq ?_
  intro x
  induction bound x with
  | zero => rfl
  | succ n ih =>
    simp only [ih, List.range_succ, List.filter_append]
    cases h : test x n <;> simp [extend, h]

/-- A uniform algorithm for both lists from the cut, period and pointwise test. -/
theorem tabulateCode_computable {cut period : α → ℕ} {test : α → ℕ → Bool}
    (hc : Computable cut) (hp : Computable period) (ht : Computable₂ test) :
    Computable (fun x => tabulateCode (cut x) (period x) (test x)) := by
  have hs : Computable₂ (fun (x : α) (r : ℕ) => test x (r + period x * cut x)) := by
    have hoff : Computable (fun z : α × ℕ => period z.1 * cut z.1) :=
      (Primrec.nat_mul.to_comp.comp hp hc).comp Computable.fst
    exact Computable₂.mk (ht.comp Computable.fst (Primrec.nat_add.to_comp.comp Computable.snd hoff))
  exact hc.pair (hp.pair ((computable_filter_range hc ht).pair (computable_filter_range hp hs)))

theorem decide_codeMem_computable {codes : α → PeriodicCode} (hc : Computable codes) :
    Computable₂ (fun x n => decide (codeMem (codes x) n)) :=
  Computable₂.mk (decide_codeMem_primrec.to_comp.comp (hc.comp Computable.fst) Computable.snd)

end Uniform

end Q474.Decision
