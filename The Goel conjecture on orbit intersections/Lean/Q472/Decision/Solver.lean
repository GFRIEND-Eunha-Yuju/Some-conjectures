import Q472.Decision.Box
import Q472.Decision.Interval
import Q472.Decision.Residue

/-!
The final search of sections 3 and 4. The arithmetic reduction supplies
cutoffs and affine lines with integer polynomial equations. Coordinates
in a number field can be expanded in a rational basis and denominators
cleared before supplying these lists. The search computes its own integer
root bounds. The hypotheses on the input are in Valid.
-/
namespace Q472.Decision.Solver

/-- Coefficients are listed in ascending order. -/
def horner : List ℤ → ℤ → ℤ
  | [], _ => 0
  | a :: p, t => a + t * horner p t

def firstCoeff : List ℤ → ℤ
  | [] => 0
  | a :: p => if a = 0 then firstCoeff p else a

theorem horner_zero (p : List ℤ) (h : firstCoeff p = 0) (t : ℤ) :
    horner p t = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    by_cases ha : a = 0
    · simp only [firstCoeff, ite_eq_left ha] at h
      simp [horner, ha, ih h]
    · simp [firstCoeff, ha] at h

/-- A nonzero root divides the lowest nonzero coefficient. -/
theorem root_bound (p : List ℤ) (t : ℤ) (h : firstCoeff p ≠ 0)
    (hz : horner p t = 0) : t.natAbs ≤ (firstCoeff p).natAbs := by
  induction p with
  | nil => exact (h rfl).elim
  | cons a p ih =>
    by_cases ha : a = 0
    · simp only [firstCoeff, ite_eq_left ha] at h ⊢
      simp only [horner, ha, zero_add, mul_eq_zero] at hz
      rcases hz with ht | hp
      · simp [ht]
      · exact ih h hp
    · simp only [firstCoeff, ite_eq_right ha]
      simp only [horner] at hz
      have he : a = t * (-horner p t) := by rw [mul_neg]; omega
      have hd : t.natAbs ∣ a.natAbs := by
        rw [he, Int.natAbs_mul]
        exact dvd_mul_right _ _
      exact Nat.le_of_dvd (by omega) hd

def limit : List (List ℤ) → ℕ
  | [] => 0
  | p :: ps => if firstCoeff p = 0 then limit ps else (firstCoeff p).natAbs

theorem limit_zero (ps : List (List ℤ)) (h : limit ps = 0) (t : ℤ) :
    ∀ p ∈ ps, horner p t = 0 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    by_cases hp : firstCoeff p = 0
    · simp only [limit, ite_eq_left hp] at h
      intro q hq
      rcases List.mem_cons.mp hq with he | hm
      · rw [he]
        exact horner_zero p hp t
      · exact ih h q hm
    · simp only [limit, ite_eq_right hp] at h
      omega

theorem limit_nonzero (ps : List (List ℤ)) (h : limit ps ≠ 0) (t : ℤ)
    (hz : ∀ p ∈ ps, horner p t = 0) : t.natAbs ≤ limit ps := by
  induction ps with
  | nil => exact (h rfl).elim
  | cons p ps ih =>
    by_cases hp : firstCoeff p = 0
    · simp only [limit, ite_eq_left hp] at h ⊢
      exact ih h (fun q hq => hz q (List.mem_cons_of_mem _ hq))
    · simp only [limit, ite_eq_right hp]
      exact root_bound p t hp (hz p (by simp))

def scan (bound : ℕ) (test : ℤ → Bool) : Bool :=
  (List.range (2 * bound + 1)).any fun i => test ((i : ℤ) - bound)

theorem scan_iff (bound : ℕ) (test : ℤ → Bool) :
    scan bound test = true ↔ ∃ t : ℤ, t.natAbs ≤ bound ∧ test t = true := by
  rw [scan, List.any_eq_true]
  constructor
  · rintro ⟨i, hi, ht⟩
    rw [List.mem_range] at hi
    exact ⟨(i : ℤ) - bound, by omega, ht⟩
  · rintro ⟨t, h, ht⟩
    refine ⟨(t + bound).toNat, List.mem_range.mpr (by omega), ?_⟩
    have he : ((t + bound).toNat : ℤ) - bound = t := by omega
    simpa only [he] using ht

structure Line where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  equations : List (List ℤ)

def Line.accepts (s : Line) (t : ℤ) : Prop :=
  0 ≤ s.a + s.b * t ∧ 0 ≤ s.c + s.d * t ∧ ∀ p ∈ s.equations, horner p t = 0

def Line.atParam (s : Line) (t : ℤ) : Bool :=
  decide (0 ≤ s.a + s.b * t) && decide (0 ≤ s.c + s.d * t) &&
    s.equations.all (fun p => decide (horner p t = 0))

theorem Line.atParam_iff (s : Line) (t : ℤ) :
    s.atParam t = true ↔ s.accepts t := by
  simp [Line.atParam, Line.accepts, List.all_eq_true, and_assoc]

def Line.solve (s : Line) : Bool :=
  if limit s.equations = 0 then Interval.intersects s.a s.b s.c s.d 0 0
  else scan (limit s.equations) s.atParam

theorem Line.solve_iff (s : Line) : s.solve = true ↔ ∃ t, s.accepts t := by
  unfold Line.solve
  split
  next h =>
    rw [Interval.intersects_iff]
    constructor
    · rintro ⟨t, h₁, h₂⟩
      exact ⟨t, h₁, h₂, limit_zero s.equations h t⟩
    · rintro ⟨t, h₁, h₂, _⟩
      exact ⟨t, h₁, h₂⟩
  next h =>
    rw [scan_iff]
    constructor
    · rintro ⟨t, _, ht⟩
      exact ⟨t, (s.atParam_iff t).mp ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, limit_nonzero s.equations h t ht.2.2, (s.atParam_iff t).mpr ht⟩

/-- A finite data object. The length of each list is the width of the strip. -/
structure Plan where
  square : ℕ
  rows : List ℕ
  cols : List ℕ
  lines : List Line

/-- The row and column bounds need only retain one witness. The line equations
may also describe genuine solutions inside the square or the strips. -/
structure Valid (test : ℕ → ℕ → Bool) (plan : Plan) : Prop where
  rows : ∀ n, n < plan.rows.length → (∃ m, test n m = true) →
    ∃ m, m < plan.rows.getD n 0 ∧ test n m = true
  cols : ∀ m, m < plan.cols.length → (∃ n, test n m = true) →
    ∃ n, n < plan.cols.getD m 0 ∧ test n m = true
  sound : ∀ s ∈ plan.lines, ∀ t, s.accepts t →
    test (s.a + s.b * t).toNat (s.c + s.d * t).toNat = true
  cover : ∀ n m, test n m = true → plan.square ≤ max n m →
    plan.rows.length ≤ n → plan.cols.length ≤ m →
    ∃ s ∈ plan.lines, ∃ t : ℤ, s.a + s.b * t = n ∧ s.c + s.d * t = m ∧
      ∀ p ∈ s.equations, horner p t = 0

def solve (test : ℕ → ℕ → Bool) (plan : Plan) : Bool :=
  Box.box test plan.square plan.square ||
    (Box.strips test plan.rows.length plan.cols.length
      (fun n => plan.rows.getD n 0) (fun m => plan.cols.getD m 0) ||
      plan.lines.any Line.solve)

theorem solve_iff (test : ℕ → ℕ → Bool) (plan : Plan) (h : Valid test plan) :
    solve test plan = true ↔ ∃ n m, test n m = true := by
  rw [solve, Bool.or_eq_true, Bool.or_eq_true, Box.box_iff,
    Box.strips_complete _ _ _ _ _ h.rows h.cols, List.any_eq_true]
  constructor
  · rintro (⟨n, m, _, _, ht⟩ | ⟨n, m, _, ht⟩ | ⟨s, hs, ht⟩)
    · exact ⟨n, m, ht⟩
    · exact ⟨n, m, ht⟩
    · obtain ⟨t, ha⟩ := s.solve_iff.mp ht
      exact ⟨_, _, h.sound s hs t ha⟩
  · rintro ⟨n, m, ht⟩
    by_cases hs : max n m < plan.square
    · exact Or.inl ⟨n, m, (max_lt_iff.mp hs).1, (max_lt_iff.mp hs).2, ht⟩
    right
    by_cases hb : n < plan.rows.length ∨ m < plan.cols.length
    · exact Or.inl ⟨n, m, hb, ht⟩
    obtain ⟨s, hmem, t, hn, hm, heq⟩ :=
      h.cover n m ht (le_of_not_gt hs) (by omega) (by omega)
    exact Or.inr ⟨s, hmem, s.solve_iff.mpr ⟨t, by omega, by omega, heq⟩⟩

open Residue in
/-- Split the two indices independently before running the finite searches.
The branch data are only used at the finitely many enumerated pairs. -/
def solveOrbits {V : Type*} [DecidableEq V] (x y : ℕ → V)
    (a b d e : ℕ) (plans : (ℕ × ℕ) → (ℕ × ℕ) → Plan) : Bool :=
  (branches a d).any fun p =>
    (branches b e).any fun q =>
      solve (fun i j => decide (x (index p i) = y (index q j))) (plans p q)

open Residue in
theorem solveOrbits_iff {V : Type*} [DecidableEq V] (x y : ℕ → V)
    (a b d e : ℕ) (plans : (ℕ × ℕ) → (ℕ × ℕ) → Plan)
    (hd : 0 < d) (he : 0 < e)
    (h : ∀ p ∈ branches a d, ∀ q ∈ branches b e,
      Valid (fun i j => decide (x (index p i) = y (index q j))) (plans p q)) :
    solveOrbits x y a b d e plans = true ↔ ∃ n m, x n = y m := by
  rw [split_iff (fun n m => x n = y m) (a := a) (b := b) hd he]
  simp only [solveOrbits, List.any_eq_true]
  constructor
  · rintro ⟨p, hp, q, hq, hs⟩
    obtain ⟨i, j, hij⟩ := (solve_iff _ _ (h p hp q hq)).mp hs
    exact ⟨p, hp, q, hq, i, j, of_decide_eq_true hij⟩
  · rintro ⟨p, hp, q, hq, i, j, hij⟩
    exact ⟨p, hp, q, hq, (solve_iff _ _ (h p hp q hq)).mpr
      ⟨i, j, decide_eq_true hij⟩⟩

end Q472.Decision.Solver
