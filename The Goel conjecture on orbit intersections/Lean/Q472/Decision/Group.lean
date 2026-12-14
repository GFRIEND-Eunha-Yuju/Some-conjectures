import Q472.Geometry.Reduction
import Q472.Decision.Solver

/-!
From a common group presentation to the finite searches of sections 3 and 4.
The outer schedules are computed from the finite quotient. Only a pair with
equal labels uses the arithmetic data for its two lifted integral orbits.
The construction of these data and the proofs of Solver.Valid are inputs.
-/

namespace Q472.Decision.Group

open Q472.Geometry.Reduction

/-- Independent cuts and periods for the lifted orbits, followed by one
finite search plan for each resulting pair of progressions. -/
structure Branch where
  leftCut : ℕ
  rightCut : ℕ
  leftPeriod : ℕ
  rightPeriod : ℕ
  plans : (ℕ × ℕ) → (ℕ × ℕ) → Solver.Plan

def Branch.run {V : Type*} [DecidableEq V] (data : Branch) (x y : ℕ → V) : Bool :=
  Solver.solveOrbits x y data.leftCut data.rightCut data.leftPeriod data.rightPeriod
    data.plans

structure Branch.Valid {V : Type*} [DecidableEq V] (data : Branch)
    (x y : ℕ → V) : Prop where
  left_pos : 0 < data.leftPeriod
  right_pos : 0 < data.rightPeriod
  plans : ∀ p ∈ Residue.branches data.leftCut data.leftPeriod,
    ∀ q ∈ Residue.branches data.rightCut data.rightPeriod,
      Solver.Valid
        (fun i j => decide (x (Residue.index p i) = y (Residue.index q j)))
        (data.plans p q)

theorem Branch.run_iff {V : Type*} [DecidableEq V] (data : Branch)
    (x y : ℕ → V) (h : data.Valid x y) :
    data.run x y = true ↔ ∃ k l, x k = y l :=
  Solver.solveOrbits_iff x y data.leftCut data.rightCut data.leftPeriod
    data.rightPeriod data.plans h.left_pos h.right_pos h.plans

variable {G S : Type*} [AddCommGroup G] [Fintype S] [DecidableEq S]
variable {r : ℕ} {π : G →+ (Fin r → ℤ)} {q : G → S}
variable {a b : Orbit π q}

/-- Incompatible quotient labels require no branch data. -/
def checkPair (s : Schedule a) (t : Schedule b) (i : Fin s.size) (j : Fin t.size)
    (data : label s i = label t j → Branch) : Bool :=
  if h : label s i = label t j then (data h).run (lifted s i) (lifted t j)
  else false

theorem checkPair_iff (s : Schedule a) (t : Schedule b) (i : Fin s.size)
    (j : Fin t.size) (data : label s i = label t j → Branch)
    (h : ∀ eq, (data eq).Valid (lifted s i) (lifted t j)) :
    checkPair s t i j data = true ↔
      label s i = label t j ∧ ∃ k l, lifted s i k = lifted t j l := by
  by_cases eq : label s i = label t j
  · rw [checkPair, dite_eq_left eq, Branch.run_iff _ _ _ (h eq)]
    exact ⟨fun hit => ⟨eq, hit⟩, fun hit => hit.2⟩
  · simp [checkPair, eq]

/-- The table is indexed by compatible pairs in a finite product. -/
def search (s : Schedule a) (t : Schedule b)
    (data : ∀ i : Fin s.size, ∀ j : Fin t.size, label s i = label t j → Branch) :
    Bool :=
  (List.finRange s.size).any fun i =>
    (List.finRange t.size).any fun j => checkPair s t i j (data i j)

theorem search_iff {e : ℕ} (he : 0 < e) (hker : ∀ z : G, π z = 0 → e • z = 0)
    (hmod : ∀ x y : G, q x = q y ↔ ∃ z : G, x - y = e • z)
    (s : Schedule a) (t : Schedule b)
    (data : ∀ i : Fin s.size, ∀ j : Fin t.size, label s i = label t j → Branch)
    (h : ∀ i j eq, (data i j eq).Valid (lifted s i) (lifted t j)) :
    search s t data = true ↔
      ∃ n m : ℕ, a.advance^[n] a.initial = b.advance^[m] b.initial := by
  rw [hit_iff he hker hmod s t]
  simp only [search, List.any_eq_true]
  constructor
  · rintro ⟨i, _, j, _, hij⟩
    exact ⟨i, j, (checkPair_iff s t i j (data i j) (h i j)).mp hij⟩
  · rintro ⟨i, j, hij⟩
    exact ⟨i, by simp, j, by simp,
      (checkPair_iff s t i j (data i j) (h i j)).mpr hij⟩

/-- Compute both quotient schedules by bounded search. -/
def solve (a b : Orbit π q)
    (data : ∀ i : Fin (schedule a).size, ∀ j : Fin (schedule b).size,
      label (schedule a) i = label (schedule b) j → Branch) : Bool :=
  search (schedule a) (schedule b) data

theorem solve_iff {e : ℕ} (he : 0 < e) (hker : ∀ z : G, π z = 0 → e • z = 0)
    (hmod : ∀ x y : G, q x = q y ↔ ∃ z : G, x - y = e • z)
    (a b : Orbit π q)
    (data : ∀ i : Fin (schedule a).size, ∀ j : Fin (schedule b).size,
      label (schedule a) i = label (schedule b) j → Branch)
    (h : ∀ i j eq, (data i j eq).Valid (lifted (schedule a) i) (lifted (schedule b) j)) :
    solve a b data = true ↔
      ∃ n m : ℕ, a.advance^[n] a.initial = b.advance^[m] b.initial :=
  search_iff he hker hmod (schedule a) (schedule b) data h

end Q472.Decision.Group
