import Mathlib

/-!
# Q476, Section 7. Height escape on the normalized curve

The point type for Northcott is the set of points over one fixed number field.
The finite sublevel sets are used only in the termination proof.
The geometric inputs are the graph degree formula and the height bound
from a globally generated power of the graph line bundle.
-/

namespace Q476.CurveDegree

variable {X : Type*}

/-- Along an injective sequence, the indices below a given height bound
form a finite set. Its upper bound need not be computed. -/
theorem northcott_eventually_gt (x : ℕ → X) (h : X → ℝ)
    (northcott : ∀ B : ℝ, Set.Finite {z : X | h z ≤ B})
    (hinj : Function.Injective x) (T : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, T < h (x n) := by
  have finite : Set.Finite (x ⁻¹' {z : X | h z ≤ T}) :=
    (northcott T).preimage hinj.injOn
  obtain ⟨last, upper⟩ := finite.bddAbove
  refine ⟨last + 1, ?_⟩
  intro n hn
  apply lt_of_not_ge
  intro low
  have late : last < n := hn
  exact (not_le_of_gt late) (upper (show n ∈ x ⁻¹' {z : X | h z ≤ T} from low))

/-- The same alternative applies to the degree-one doubling branches. -/
theorem repeat_or_eventually_gt (x : ℕ → X) (h : X → ℝ)
    (northcott : ∀ B : ℝ, Set.Finite {z : X | h z ≤ B}) (T : ℝ) :
    (∃ i j : ℕ, i < j ∧ x i = x j) ∨ ∃ N : ℕ, ∀ n ≥ N, T < h (x n) := by
  by_cases repeated : ∃ i j : ℕ, i < j ∧ x i = x j
  · exact Or.inl repeated
  right
  refine northcott_eventually_gt x h northcott ?_ T
  intro i j same
  rcases lt_trichotomy i j with earlier | equal | later
  · exact (repeated ⟨i, j, earlier, same⟩).elim
  · exact equal
  · exact (repeated ⟨j, i, later, same.symm⟩).elim

theorem bounded_implies_repeat (x : ℕ → X) (h : X → ℝ)
    (northcott : ∀ B : ℝ, Set.Finite {z : X | h z ≤ B}) (T : ℝ)
    (bounded : ∀ n, h (x n) ≤ T) :
    ∃ i j : ℕ, i < j ∧ x i = x j := by
  rcases repeat_or_eventually_gt x h northcott T with repeated | ⟨N, high⟩
  · exact repeated
  · exact (not_lt_of_ge (bounded N) (high N le_rfl)).elim

/-- Positivity of the degree of O(-3,2) on the graph. -/
theorem graph_degree_pos (degree : ℕ) (curveDegree : ℤ)
    (atLeastTwo : 2 ≤ degree) (positive : 0 < curveDegree) :
    0 < (2 * (degree : ℤ) - 3) * curveDegree := by
  exact mul_pos (by omega) positive

/-- The graph inequality with additive error E gives (6) with C = E / 2. -/
theorem step_of_graph_bound (x : ℕ → X) (h : X → ℝ) (E : ℝ)
    (bound : ∀ n, 3 * h (x n) ≤ 2 * h (x (n + 1)) + E) :
    ∀ n, (3 / 2 : ℝ) * h (x n) - E / 2 ≤ h (x (n + 1)) := by
  intro n
  linarith only [bound n]

/-- Adjoining the base threshold handles the empty target as well. -/
def cutoff {H : Type*} [LinearOrder H] (base : H) (h : X → H) (target : Finset X) : H :=
  (insert base (target.image h)).max' (Finset.insert_nonempty _ _)

theorem cutoff_spec {H : Type*} [LinearOrder H] (base : H) (h : X → H)
    (target : Finset X) :
    base ≤ cutoff base h target ∧ ∀ z ∈ target, h z ≤ cutoff base h target := by
  unfold cutoff
  constructor
  · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  · intro z hz
    exact Finset.le_max' _ _ (Finset.mem_insert.mpr
      (Or.inr (Finset.mem_image_of_mem h hz)))

/-- Strict crossing is essential at the fixed height 2C. -/
theorem permanent_escape (x : ℕ → X) (h : X → ℝ) (C T : ℝ)
    (step : ∀ n, (3 / 2 : ℝ) * h (x n) - C ≤ h (x (n + 1)))
    (threshold : 2 * C ≤ T) {N : ℕ} (cross : T < h (x N)) :
    ∀ n ≥ N, T < h (x n) ∧ h (x n) < h (x (n + 1)) := by
  have growth : ∀ n, T < h (x n) → h (x n) < h (x (n + 1)) := by
    intro n high
    linarith only [step n, threshold, high]
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨cross, growth N cross⟩
  | succ n _ ih => exact ⟨ih.1.trans ih.2, growth (n + 1) (ih.1.trans ih.2)⟩

/-- Filter the finite prefix whenever the whole tail exceeds the target heights. -/
theorem hits_of_high_tail [DecidableEq X] (x : ℕ → X) (h : X → ℝ) (T : ℝ)
    (target : Finset X) (bounded : ∀ z ∈ target, h z ≤ T)
    {N : ℕ} (high : ∀ n ≥ N, T < h (x n)) :
    ∀ n, x n ∈ target ↔ n ∈ (Finset.range N).filter (fun m ↦ x m ∈ target) := by
  intro n
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hit
    exact ⟨lt_of_not_ge fun hn => (not_lt_of_ge (bounded _ hit)) (high n hn), hit⟩
  · exact And.right

theorem hits_before_escape [DecidableEq X] (x : ℕ → X) (h : X → ℝ) (C T : ℝ)
    (target : Finset X)
    (step : ∀ n, (3 / 2 : ℝ) * h (x n) - C ≤ h (x (n + 1)))
    (threshold : 2 * C ≤ T) (bounded : ∀ z ∈ target, h z ≤ T)
    {N : ℕ} (cross : T < h (x N)) :
    ∀ n, x n ∈ target ↔ n ∈ (Finset.range N).filter (fun m ↦ x m ∈ target) :=
  hits_of_high_tail x h T target bounded
    (fun n hn => (permanent_escape x h C T step threshold cross n hn).1)

/-- The two parallel tests for a degree-at-least-two map are exhaustive.
In the escape branch the certificate also describes every hitting time. -/
theorem repeat_or_finite_prefix [DecidableEq X] (x : ℕ → X) (h : X → ℝ)
    (C : ℝ) (target : Finset X)
    (northcott : ∀ B : ℝ, Set.Finite {z : X | h z ≤ B})
    (step : ∀ n, (3 / 2 : ℝ) * h (x n) - C ≤ h (x (n + 1))) :
    (∃ i j : ℕ, i < j ∧ x i = x j) ∨
    ∃ N : ℕ, cutoff (2 * C) h target < h (x N) ∧
      (∀ n, x n ∈ target ↔ n ∈ (Finset.range N).filter (fun m ↦ x m ∈ target)) := by
  rcases repeat_or_eventually_gt x h northcott (cutoff (2 * C) h target) with
    repeated | ⟨N, high⟩
  · exact Or.inl repeated
  · obtain ⟨threshold, bounded⟩ := cutoff_spec (2 * C) h target
    exact Or.inr ⟨N, high N le_rfl,
      hits_before_escape x h C _ target step threshold bounded (high N le_rfl)⟩

end Q476.CurveDegree
