import Q474.Decision.Computable

namespace Q474.Decision

variable {α β γ : Type*}

private def pairResults (a : Part β) (b : Part γ) : Part (β × γ) :=
  a.bind fun u => b.map fun v => (u, v)

private theorem pairResults_partrec [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → Part β} {g : α → Part γ} (hf : Partrec f) (hg : Partrec g) :
    Partrec (fun x => pairResults (f x) (g x)) := by
  have hp : Computable₂ (fun (z : α × β) (v : γ) => (z.2, v)) :=
    Computable₂.mk ((Computable.snd.comp Computable.fst).pair Computable.snd)
  have hm : Partrec₂ (fun (x : α) (u : β) => (g x).map fun v => (u, v)) :=
    ((hg.comp Computable.fst).map hp).to₂
  exact hf.bind hm

private def partialFilterRange (test : ℕ → Part Bool) (n : ℕ) : Part (List ℕ) :=
  Nat.rec (motive := fun _ => Part (List ℕ)) (Part.some [])
    (fun i prev => prev.bind fun l =>
      (test i).map fun keep => bif keep then l ++ [i] else l) n

private theorem partialFilterRange_partrec [Primcodable α]
    {bound : α → ℕ} {test : α → ℕ → Part Bool} (hb : Computable bound) (ht : Partrec₂ test) :
    Partrec (fun x => partialFilterRange (test x) (bound x)) := by
  have hi : Computable (fun z : α × ℕ × List ℕ => z.2.1) :=
    Computable.fst.comp Computable.snd
  have hl : Computable (fun z : α × ℕ × List ℕ => z.2.2) :=
    Computable.snd.comp Computable.snd
  have hadd : Computable₂ (fun (z : α × ℕ × List ℕ) (keep : Bool) =>
      bif keep then z.2.2 ++ [z.2.1] else z.2.2) :=
    Computable₂.mk (Computable.cond Computable.snd
      ((Computable.list_concat.comp hl hi).comp Computable.fst) (hl.comp Computable.fst))
  have hs : Partrec₂ (fun (x : α) (z : ℕ × List ℕ) =>
      (test x z.1).map fun keep => bif keep then z.2 ++ [z.1] else z.2) :=
    ((ht.comp Computable.fst hi).map hadd).to₂
  exact Partrec.nat_rec hb (Partrec.const' (Part.some ([] : List ℕ))) hs

private theorem partialFilterRange_eq {test : ℕ → Part Bool} {truth : ℕ → Bool} {n : ℕ}
    (ht : ∀ i < n, test i = Part.some (truth i)) :
    partialFilterRange test n = Part.some ((List.range n).filter truth) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((partialFilterRange test n).bind fun l =>
      (test n).map fun keep => bif keep then l ++ [n] else l) = _
    rw [ih (fun i hi => ht i (Nat.lt_succ_of_lt hi)), ht n (Nat.lt_succ_self n),
      Part.bind_some, Part.map_some, List.range_succ, List.filter_append]
    cases h : truth n <;> simp [h]

private def partialTableAt (test : α → ℕ → Part Bool) (x : α) (bounds : ℕ × ℕ) :
    Part PeriodicCode :=
  pairResults (Part.some bounds.1) (pairResults (Part.some bounds.2)
    (pairResults (partialFilterRange (test x) bounds.1)
      (partialFilterRange (fun r => test x (r + bounds.2 * bounds.1)) bounds.2)))

private theorem partialTableAt_partrec [Primcodable α] {test : α → ℕ → Part Bool}
    (ht : Partrec₂ test) : Partrec₂ (partialTableAt test) := by
  have hc : Computable (fun z : α × ℕ × ℕ => z.2.1) := Computable.fst.comp Computable.snd
  have hp : Computable (fun z : α × ℕ × ℕ => z.2.2) := Computable.snd.comp Computable.snd
  have hearly : Partrec₂ (fun (z : α × ℕ × ℕ) (i : ℕ) => test z.1 i) :=
    ht.comp (Computable.fst.comp Computable.fst) Computable.snd
  have hlate : Partrec₂ (fun (z : α × ℕ × ℕ) (r : ℕ) => test z.1 (r + z.2.2 * z.2.1)) :=
    ht.comp (Computable.fst.comp Computable.fst)
      (Primrec.nat_add.to_comp.comp Computable.snd
        ((Primrec.nat_mul.to_comp.comp hp hc).comp Computable.fst))
  exact pairResults_partrec hc.partrec (pairResults_partrec hp.partrec
    (pairResults_partrec (partialFilterRange_partrec hc hearly)
      (partialFilterRange_partrec hp hlate)))

/-- First obtain the two bounds. Only then run the two finite sampling loops. -/
def partialTabulateCode (cut period : α → Part ℕ) (test : α → ℕ → Part Bool)
    (x : α) : Part PeriodicCode :=
  (pairResults (cut x) (period x)).bind (partialTableAt test x)

theorem partialTabulateCode_partrec [Primcodable α]
    {cut period : α → Part ℕ} {test : α → ℕ → Part Bool}
    (hc : Partrec cut) (hp : Partrec period) (ht : Partrec₂ test) :
    Partrec (partialTabulateCode cut period test) :=
  (pairResults_partrec hc hp).bind (partialTableAt_partrec ht)

/-- Only the indices actually sampled have to return answers. -/
theorem partialTabulateCode_eq {cut period : α → Part ℕ} {test : α → ℕ → Part Bool}
    {x : α} {c p : ℕ} {truth : ℕ → Bool}
    (hc : cut x = Part.some c) (hp : period x = Part.some p)
    (hearly : ∀ i < c, test x i = Part.some (truth i))
    (hlate : ∀ r < p, test x (r + p * c) = Part.some (truth (r + p * c))) :
    partialTabulateCode cut period test x = Part.some (tabulateCode c p truth) := by
  have hs := partialFilterRange_eq (test := fun r => test x (r + p * c))
    (truth := fun r => truth (r + p * c)) (n := p) hlate
  simp only [partialTabulateCode, hc, hp, pairResults, Part.bind_some, Part.map_some,
    partialTableAt, partialFilterRange_eq hearly, hs, tabulateCode]

def partialCodeDecision (codes : α → Part PeriodicCode) (x : α) (n : ℕ) : Part Bool :=
  (codes x).map fun t => decide (codeMem t n)

theorem partialCodeDecision_partrec [Primcodable α] {codes : α → Part PeriodicCode}
    (hc : Partrec codes) : Partrec₂ (partialCodeDecision codes) := by
  have hd : Computable₂ (fun (z : α × ℕ) (t : PeriodicCode) => decide (codeMem t z.2)) :=
    Computable₂.mk (decide_codeMem_primrec.to_comp.comp Computable.snd
      (Computable.snd.comp Computable.fst))
  exact (hc.comp Computable.fst).map hd

/-- A pointwise promise on an input suffices, with no assumptions on other inputs. -/
theorem partialCodeDecision_correct {cut period : α → Part ℕ} {test : α → ℕ → Part Bool}
    {x : α} {c p : ℕ} {truth : ℕ → Bool}
    (hc : cut x = Part.some c) (hp : period x = Part.some p)
    (hearly : ∀ i < c, test x i = Part.some (truth i))
    (hlate : ∀ r < p, test x (r + p * c) = Part.some (truth (r + p * c)))
    (hpos : 0 < p) (step : ∀ n, c ≤ n → truth (n + p) = truth n) (n : ℕ) :
    partialCodeDecision (partialTabulateCode cut period test) x n = Part.some (truth n) := by
  rw [partialCodeDecision, partialTabulateCode_eq hc hp hearly hlate, Part.map_some]
  have h := tabulateCode_correct hpos step n
  cases e : truth n <;> simp [e] at h <;> simp [h]

end Q474.Decision
