import Q476.CurveAffineExactBound

/-! Exact affine escape over a decidable algebraic extension of the rationals.
Only arithmetic, equality and the search for integer polynomial relations
are executed. All number fields and complex embeddings occur in proofs. -/

namespace Q476.CurveAffineExact

variable {L : Type*} [Field L]

private theorem orbit (a b x : L) (n : ℕ) :
    ∃ y : L, (Option.map (fun t => a * t + b))^[n] (some x) = some y ∧
      (a - 1) * y + b = a ^ n * ((a - 1) * x + b) ∧
      (a = 1 → y = x + (n : L) * b) := by
  induction n with
  | zero => exact ⟨x, rfl, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨y, value, diff, translation⟩ := ih
    refine ⟨a * y + b, ?_, ?_, ?_⟩
    · simp only [Function.iterate_succ_apply', value, Option.map_some]
    · calc
        _ = a * ((a - 1) * y + b) := by ring
        _ = _ := by rw [diff, pow_succ]; ring
    · intro h
      rw [translation h, h, Nat.cast_succ]
      ring

private theorem distinct (a : L) (ha : a ≠ 0) (N : ℕ)
    (h : ∀ i : Fin N, a ^ (i.val + 1) ≠ 1) :
    Function.Injective (fun i : Fin (N + 1) => a ^ (i : ℕ)) := by
  have different (i j : ℕ) (lt : i < j) (le : j ≤ N) (eq : a ^ i = a ^ j) : False := by
    apply h ⟨j - i - 1, by omega⟩
    change a ^ (j - i - 1 + 1) = 1
    apply mul_right_cancel₀ (pow_ne_zero i ha)
    rw [← pow_add, one_mul, show j - i - 1 + 1 + i = j by omega]
    exact eq.symm
  intro i j eq
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with lt | same | gt
  · exact (different i j lt (Nat.le_of_lt_succ j.isLt) eq).elim
  · exact same
  · exact (different j i gt (Nat.le_of_lt_succ i.isLt) eq.symm).elim

variable [CharZero L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L] [DecidableEq L]

private def translationLimit (b x : L) (t : Option L) : ℕ :=
  bound ((t.getD 0 - x) / b)

private def dilationLimit (a b x : L) (t : Option L) : ℕ :=
  powerLimit a (((a - 1) * t.getD 0 + b) / ((a - 1) * x + b))

/-- The strict cutoff includes the case of an empty target list.
For a dilation, the first N powers must also avoid 1. -/
def check (a b : L) (z : Option L) (S : List (Option L)) (N : ℕ) : Bool :=
  match z with
  | none => false
  | some x =>
    if a = 0 ∨ (a - 1) * x + b = 0 then false
    else if a = 1 then decide (S.toFinset.sup (translationLimit b x) < N)
    else decide (S.toFinset.sup (dilationLimit a b x) < N ∧
      ∀ i : Fin N, a ^ (i.val + 1) ≠ 1)

theorem safe (a b : L) (z : Option L) (S : List (Option L)) (N : ℕ)
    (h : check a b z S N = true) :
    ∀ n ≥ N, (Option.map (fun y => a * y + b))^[n] z ∉ S := by
  cases z with
  | none => simp [check] at h
  | some x =>
    by_cases fixed : a = 0 ∨ (a - 1) * x + b = 0
    · rw [check, if_pos fixed] at h
      contradiction
    have ha : a ≠ 0 := fun e => fixed (Or.inl e)
    have hx : (a - 1) * x + b ≠ 0 := fun e => fixed (Or.inr e)
    intro n hn hit
    obtain ⟨y, value, diff, translation⟩ := orbit a b x n
    rw [value] at hit
    have mem : some y ∈ S.toFinset := List.mem_toFinset.mpr hit
    by_cases h1 : a = 1
    · rw [check, if_neg fixed, if_pos h1, decide_eq_true_eq] at h
      have hb : b ≠ 0 := by simpa [h1] using hx
      have time : n ≤ translationLimit b x (some y) := by
        change n ≤ bound ((y - x) / b)
        rw [translation h1, add_sub_cancel_left, mul_div_cancel_right₀ _ hb]
        exact nat_bound (L := L) n
      exact (not_lt_of_ge ((hn.trans time).trans
        (Finset.le_sup (f := translationLimit b x) mem))) h
    · rw [check, if_neg fixed, if_neg h1, decide_eq_true_eq] at h
      have upper : N + 1 ≤ dilationLimit a b x (some y) := by
        refine hit_bound a (((a - 1) * y + b) / ((a - 1) * x + b)) N n
          ((Nat.zero_le _).trans_lt h.1) hn ?_
          (distinct a ha N h.2)
        change a ^ n = ((a - 1) * y + b) / ((a - 1) * x + b)
        rw [diff, mul_div_cancel_right₀ _ hx]
      exact (not_lt_of_ge (((Nat.le_succ N).trans upper).trans
        (Finset.le_sup (f := dilationLimit a b x) mem))) h.1

theorem complete (a b : L) (z : Option L) (S : List (Option L)) (ha : a ≠ 0)
    (inj : Function.Injective (fun n : ℕ => (Option.map (fun y => a * y + b))^[n] z)) :
    ∃ N, check a b z S N = true := by
  have moved : (Option.map (fun y => a * y + b)) z ≠ z := by
    intro eq
    exact (one_ne_zero : (1 : ℕ) ≠ 0) (@inj 1 0 eq)
  cases z with
  | none => exact (moved rfl).elim
  | some x =>
    have fixed : ¬(a = 0 ∨ (a - 1) * x + b = 0) := by
      rintro (h | h)
      · exact ha h
      · apply moved
        change some (a * x + b) = some x
        apply congrArg some
        linear_combination h
    by_cases h1 : a = 1
    · refine ⟨S.toFinset.sup (translationLimit b x) + 1, ?_⟩
      rw [check, if_neg fixed, if_pos h1, decide_eq_true_eq]
      exact Nat.lt_succ_self _
    refine ⟨S.toFinset.sup (dilationLimit a b x) + 1, ?_⟩
    rw [check, if_neg fixed, if_neg h1, decide_eq_true_eq]
    refine ⟨Nat.lt_succ_self _, ?_⟩
    intro i same
    obtain ⟨y, hy, dy, _⟩ := orbit a b x (i.val + 1)
    rw [same, one_mul] at dy
    have eq : y = x := mul_left_cancel₀ (sub_ne_zero.mpr h1) (add_right_cancel dy)
    exact (Nat.succ_ne_zero i.val) (@inj (i.val + 1) 0 (hy.trans (congrArg some eq)))

end Q476.CurveAffineExact
