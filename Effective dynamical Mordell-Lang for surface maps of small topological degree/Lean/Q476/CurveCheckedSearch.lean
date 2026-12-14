import Q476.CurveCheckedData

/-! Interleave the search for a repeated point with all finite escape
certificates. The projection and the return type are not runtime inputs. -/

namespace Q476.CurveCheckedData

open Q476.Algo

variable {X : Type*} [DecidableEq X]

def search (y : ℕ → X) (mark : ℕ → Bool) (whole : Bool)
    (check : ℕ → ℕ → Bool)
    (entire : whole = true → ∀ n, mark n = true)
    (safe : ∀ c N, check c N = true → ∀ n ≥ N, mark n ≠ true)
    (complete : whole ≠ true → Function.Injective y → ∃ c N, check c N = true) :
    {o : Outcome // Outcome.Valid y mark o} := by
  if all : whole = true then
    exact ⟨.whole, entire all⟩
  else
    let stop := fun k => check (Nat.unpair k).1 (Nat.unpair k).2
    have alternative : (∃ i j, i < j ∧ y i = y j) ∨ ∃ k, stop k = true := by
      by_cases inj : Function.Injective y
      · obtain ⟨c, N, h⟩ := complete all inj
        exact Or.inr ⟨Nat.pair c N, by simpa only [stop, Nat.unpair_pair] using h⟩
      obtain ⟨i, d, hd, rep⟩ := exists_repeat_of_not_injective y inj
      exact Or.inl ⟨i, i + d, by omega, rep⟩
    let k := Nat.find (CurveSearch.halts y stop alternative)
    have passed : CurveSearch.accepted y stop k = true :=
      Nat.find_spec (CurveSearch.halts y stop alternative)
    if repeatFound : 0 < (Nat.unpair k).2 ∧
        y (Nat.unpair k).1 = y ((Nat.unpair k).1 + (Nat.unpair k).2) then
      exact ⟨.cycle (Nat.unpair k).1 (Nat.unpair k).2, repeatFound⟩
    else
      simp only [CurveSearch.accepted, Bool.or_eq_true, decide_eq_true_eq] at passed
      exact ⟨.cutoff (Nat.unpair k).2, safe (Nat.unpair k).1 (Nat.unpair k).2
        (passed.resolve_left repeatFound)⟩

def searchData (x : ℕ → X) (hit : X → Bool) (i j : ℕ) (hj : 0 < j)
    (g : X → Option X) (legal : ∀ n, g (x n) = some (x (n + 1)))
    (whole : ℕ → Bool) (check : ℕ → ℕ → ℕ → Bool)
    (entire : ∀ r < j, whole r = true → ∀ n, hit (x (i + j * n + r)) = true)
    (safe : ∀ r < j, ∀ c N, check r c N = true →
      ∀ n ≥ N, hit (x (i + j * n + r)) ≠ true)
    (complete : ∀ r < j, whole r ≠ true → Function.Injective (fun n => x (i + j * n)) →
      ∃ c N, check r c N = true) :
    CurveReduction.Data x hit i j :=
  data x hit i j hj g legal fun r hr =>
    search _ _ (whole r) (check r) (entire r hr) (safe r hr) (complete r hr)

end Q476.CurveCheckedData
