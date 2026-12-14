import Mathlib.Data.Nat.Basic

/-!
Finite searches in sections 3 and 4 of Q472. All cutoffs are exclusive.
The equality test and the computable bounds for individual rows and columns
come from the orbit reductions. A constant orbit can use a single representative.
-/

namespace Q472.Decision.Box

private def scan (test : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => test n || scan test n

private theorem scan_iff (test : ℕ → Bool) (bound : ℕ) :
    scan test bound = true ↔ ∃ n, n < bound ∧ test n = true := by
  induction bound with
  | zero => simp [scan]
  | succ bound ih =>
    rw [scan, Bool.or_eq_true, ih]
    constructor
    · rintro (hit | ⟨n, hn, hit⟩)
      · exact ⟨bound, Nat.lt_succ_self bound, hit⟩
      · exact ⟨n, Nat.lt_succ_of_lt hn, hit⟩
    · rintro ⟨n, hn, hit⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h | h
      · exact Or.inr ⟨n, h, hit⟩
      · exact Or.inl (h ▸ hit)

private def rows (test : ℕ → ℕ → Bool) (width : ℕ) (rowBound : ℕ → ℕ) : Bool :=
  scan (fun n => scan (test n) (rowBound n)) width

private theorem rows_iff (test : ℕ → ℕ → Bool) (width : ℕ) (rowBound : ℕ → ℕ) :
    rows test width rowBound = true ↔
      ∃ n m, n < width ∧ m < rowBound n ∧ test n m = true := by
  unfold rows
  rw [scan_iff]
  constructor
  · rintro ⟨n, hn, found⟩
    obtain ⟨m, hm, hit⟩ := (scan_iff (test n) (rowBound n)).mp found
    exact ⟨n, m, hn, hm, hit⟩
  · rintro ⟨n, m, hn, hm, hit⟩
    exact ⟨n, hn, (scan_iff (test n) (rowBound n)).mpr ⟨m, hm, hit⟩⟩

/-- Search the rectangle below the two cutoffs without constructing a list of pairs. -/
def box (test : ℕ → ℕ → Bool) (width height : ℕ) : Bool :=
  rows test width (fun _ => height)

theorem box_iff (test : ℕ → ℕ → Bool) (width height : ℕ) :
    box test width height = true ↔ ∃ n m, n < width ∧ m < height ∧ test n m = true :=
  rows_iff test width (fun _ => height)

/-- Search the union of two strips with a separate cutoff for each fixed index. -/
def strips (test : ℕ → ℕ → Bool) (width height : ℕ) (rowBound colBound : ℕ → ℕ) :
    Bool :=
  rows test width rowBound || rows (fun m n => test n m) height colBound

theorem strips_iff (test : ℕ → ℕ → Bool) (width height : ℕ)
    (rowBound colBound : ℕ → ℕ) :
    strips test width height rowBound colBound = true ↔
      ∃ n m, ((n < width ∧ m < rowBound n) ∨ (m < height ∧ n < colBound m)) ∧
        test n m = true := by
  unfold strips
  rw [Bool.or_eq_true, rows_iff, rows_iff]
  constructor
  · rintro (⟨n, m, hn, hm, hit⟩ | ⟨m, n, hm, hn, hit⟩)
    · exact ⟨n, m, Or.inl ⟨hn, hm⟩, hit⟩
    · exact ⟨n, m, Or.inr ⟨hm, hn⟩, hit⟩
  · rintro ⟨n, m, region, hit⟩
    rcases region with ⟨hn, hm⟩ | ⟨hm, hn⟩
    · exact Or.inl ⟨n, m, hn, hm, hit⟩
    · exact Or.inr ⟨m, n, hm, hn, hit⟩

/-- A bound need only capture one witness in each nonempty row or column.
This covers constant orbits even when a whole row or column consists of hits. -/
theorem strips_complete (test : ℕ → ℕ → Bool) (width height : ℕ)
    (rowBound colBound : ℕ → ℕ)
    (rowsCover : ∀ n, n < width → (∃ m, test n m = true) →
      ∃ m, m < rowBound n ∧ test n m = true)
    (colsCover : ∀ m, m < height → (∃ n, test n m = true) →
      ∃ n, n < colBound m ∧ test n m = true) :
    strips test width height rowBound colBound = true ↔
      ∃ n m, (n < width ∨ m < height) ∧ test n m = true := by
  rw [strips_iff]
  constructor
  · rintro ⟨n, m, region, hit⟩
    rcases region with h | h
    · exact ⟨n, m, Or.inl h.1, hit⟩
    · exact ⟨n, m, Or.inr h.1, hit⟩
  · rintro ⟨n, m, region, hit⟩
    rcases region with hn | hm
    · obtain ⟨k, hk, found⟩ := rowsCover n hn ⟨m, hit⟩
      exact ⟨n, k, Or.inl ⟨hn, hk⟩, found⟩
    · obtain ⟨k, hk, found⟩ := colsCover m hm ⟨n, hit⟩
      exact ⟨k, m, Or.inr ⟨hm, hk⟩, found⟩

end Q472.Decision.Box
