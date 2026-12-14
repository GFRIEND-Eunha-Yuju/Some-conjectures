import Q474.Decision.Classes
import Q474.Decision.Computable

namespace Q474.Decision

/-- The first list holds individual indices through the inclusive bound.
The second holds the starting residues of the other classes. -/
def finiteCode (w N : ℕ) (f test : ℕ → Bool) : List ℕ × List ℕ :=
  ((List.range (N + 1)).filter (fun n => f (n % w) && test n),
    (List.range w).filter (fun r => !(f r)))

section Uniform

variable {α : Type*} [Primcodable α]

private theorem filterRange_computable {bound : α → ℕ} {test : α → ℕ → Bool}
    (hb : Computable bound) (ht : Computable₂ test) :
    Computable (fun x => (List.range (bound x)).filter (test x)) :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
    (tabulateCode_computable hb (Computable.const 0) ht)))

theorem finiteCode_computable {w N : α → ℕ} {f test : α → ℕ → Bool}
    (hw : Computable w) (hN : Computable N) (hf : Computable₂ f) (ht : Computable₂ test) :
    Computable (fun x => finiteCode (w x) (N x) (f x) (test x)) := by
  have hr : Computable (fun z : α × ℕ => z.2 % w z.1) :=
    Primrec.nat_mod.to_comp.comp Computable.snd (hw.comp Computable.fst)
  have hs : Computable₂ (fun (x : α) (n : ℕ) => f x (n % w x) && test x n) :=
    Computable₂.mk (Primrec.and.to_comp.comp (hf.comp Computable.fst hr)
      (ht.comp Computable.fst Computable.snd))
  have hu : Computable₂ (fun (x : α) (r : ℕ) => !(f x r)) :=
    Primrec.not.to_comp.comp₂ hf
  exact (filterRange_computable (Computable.succ.comp hN) hs).pair (filterRange_computable hw hu)

private def scanMax (score : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun r old => max old (score r)) n

private theorem scanMax_le_iff (score : ℕ → ℕ) (n b : ℕ) :
    scanMax score n ≤ b ↔ ∀ r < n, score r ≤ b := by
  induction n with
  | zero => simp [scanMax]
  | succ n ih =>
    change max (scanMax score n) (score n) ≤ b ↔ _
    rw [max_le_iff, ih]
    constructor
    · rintro ⟨h, hn⟩ r hr
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
      · exact h r hlt
      · exact hn
    · intro h
      exact ⟨fun r hr => h r (Nat.lt_succ_of_lt hr), h n (Nat.lt_succ_self n)⟩

private theorem scanMax_eq_threshold (w : ℕ) (f : ℕ → Bool) (M : ℕ → ℕ) :
    scanMax (fun r => bif f r then w * (M r - 1) + r else 0) w = finiteThreshold w f M := by
  have h (b : ℕ) : scanMax (fun r => bif f r then w * (M r - 1) + r else 0) w ≤ b ↔
      finiteThreshold w f M ≤ b := by
    rw [scanMax_le_iff, finiteThreshold_le_iff]
    constructor
    · intro hs r hr hf
      simpa [hf] using hs r hr
    · intro hs r hr
      cases hf : f r with
      | false => exact Nat.zero_le b
      | true => exact hs r hr hf
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

private theorem scanMax_computable {w : α → ℕ} {score : α → ℕ → ℕ}
    (hw : Computable w) (hs : Computable₂ score) :
    Computable (fun x => scanMax (score x) (w x)) := by
  have hstep : Computable₂ (fun (x : α) (z : ℕ × ℕ) => max z.2 (score x z.1)) :=
    Computable₂.mk (Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hs.comp Computable.fst (Computable.fst.comp Computable.snd)))
  exact Computable.nat_rec hw (Computable.const 0) hstep

/-- Scan the local cuts, using zero for a residue excluded from the maximum. -/
theorem finiteThreshold_computable {w : α → ℕ} {f : α → ℕ → Bool} {M : α → ℕ → ℕ}
    (hw : Computable w) (hf : Computable₂ f) (hM : Computable₂ M) :
    Computable (fun x => finiteThreshold (w x) (f x) (M x)) := by
  have hm : Computable (fun z : α × ℕ => M z.1 z.2 - 1) :=
    Primrec.nat_sub.to_comp.comp (hM.comp Computable.fst Computable.snd) (Computable.const 1)
  have hs : Computable₂ (fun (x : α) (r : ℕ) =>
      bif f x r then w x * (M x r - 1) + r else 0) :=
    Computable₂.mk (Computable.cond (hf.comp Computable.fst Computable.snd)
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (hw.comp Computable.fst) hm) Computable.snd)
      (Computable.const 0))
  exact (scanMax_computable hw hs).of_eq fun x => scanMax_eq_threshold (w x) (f x) (M x)

theorem finiteCodeOfCuts_computable {w : α → ℕ} {f test : α → ℕ → Bool} {M : α → ℕ → ℕ}
    (hw : Computable w) (hf : Computable₂ f) (hM : Computable₂ M) (ht : Computable₂ test) :
    Computable (fun x => finiteCode (w x) (finiteThreshold (w x) (f x) (M x)) (f x) (test x)) :=
  finiteCode_computable hw (finiteThreshold_computable hw hf hM) hf ht

end Uniform

variable {w N : ℕ} {f test : ℕ → Bool} {hit : ℕ → Prop} {M : ℕ → ℕ}

theorem mem_finiteCode_fst (n : ℕ) :
    n ∈ (finiteCode w N f test).1 ↔ n ≤ N ∧ f (n % w) = true ∧ test n = true := by
  simp [finiteCode, Nat.lt_succ_iff]

theorem mem_finiteCode_snd (r : ℕ) :
    r ∈ (finiteCode w N f test).2 ↔ r ∈ fullResidues w f := by
  simp [finiteCode, fullResidues]

/-- A global scan may query some indices past their individual class cuts.
The oracle is required to be correct through the global bound. -/
theorem finiteCode_fst_iff (hw : 0 < w) (hN : finiteThreshold w f M ≤ N)
    (hcut : ∀ r, r < w → f r = true → ∀ m, hit (w * m + r) → m < M r)
    (htest : ∀ n ≤ N, test n = true ↔ hit n) (n : ℕ) :
    n ∈ (finiteCode w N f test).1 ↔ n ∈ finiteAnswers w f M test := by
  rw [mem_finiteCode_fst]
  constructor
  · rintro ⟨hn, hf, ht⟩
    have hc := hcut (n % w) (Nat.mod_lt n hw) hf (n / w)
    rw [Nat.add_comm, Nat.mod_add_div] at hc
    exact (mem_finiteAnswers hw n).mpr ⟨hf, hc ((htest n hn).mp ht), ht⟩
  · intro hn
    obtain ⟨hf, _, ht⟩ := (mem_finiteAnswers hw n).mp hn
    exact ⟨(finiteAnswers_le_threshold hw hn).trans hN, hf, ht⟩

theorem finiteCode_toFinset (hw : 0 < w)
    (hcut : ∀ r, r < w → f r = true → ∀ m, hit (w * m + r) → m < M r)
    (htest : ∀ n ≤ finiteThreshold w f M, test n = true ↔ hit n) :
    (finiteCode w (finiteThreshold w f M) f test).1.toFinset = finiteAnswers w f M test ∧
    (finiteCode w (finiteThreshold w f M) f test).2.toFinset = fullResidues w f := by
  constructor
  · apply Finset.ext
    intro n
    rw [List.mem_toFinset, finiteCode_fst_iff hw le_rfl hcut htest]
  · apply Finset.ext
    intro r
    rw [List.mem_toFinset, mem_finiteCode_snd]

theorem finiteCode_progressions (hw : 0 < w) (hN : finiteThreshold w f M ≤ N)
    (hcut : ∀ r, r < w → f r = true → ∀ m, hit (w * m + r) → m < M r)
    (htest : ∀ n ≤ N, test n = true ↔ hit n)
    (hfull : ∀ r, r < w → f r = false → ∀ m, hit (w * m + r)) (n : ℕ) :
    (n ∈ (finiteCode w N f test).1 ∨
      ∃ r ∈ (finiteCode w N f test).2, ∃ m : ℕ, n = r + w * m) ↔ hit n := by
  have ht : ∀ r, r < w → f r = true → ∀ m, m < M r →
      (test (w * m + r) = true ↔ hit (w * m + r)) := by
    intro r hr hf m hm
    apply htest
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left w (Nat.le_sub_one_of_lt hm)) r).trans
      ((finiteThreshold_le_iff N).mp hN r hr hf)
  simp only [finiteCode_fst_iff hw hN hcut htest, mem_finiteCode_snd]
  exact allClasses_progressions hw hcut ht hfull n

end Q474.Decision
