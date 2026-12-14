import Mathlib
import Q476.GrowthMain
import Q476.AlgoSolve

/-! Evaluating the growth test and connecting it to the three simultaneous
    searches. Point and edge comparisons take exact Boolean values as inputs. -/

namespace Q476.Growth

/-- At most L+1 point checks and L edge checks are needed for each start. -/
def checkWindow (point edge : ℕ → Bool) (L s : ℕ) : Bool :=
  ((List.range (L+1)).all fun j => point (s+j)) &&
    ((List.range L).all fun j => edge (s+j))

theorem checkWindow_iff {h : ℕ → ℝ} {E : ℕ → Prop} {b T : ℝ}
    {point edge : ℕ → Bool}
    (point_iff : ∀ i, point i = true ↔ ¬ E i ∧ T < h i)
    (edge_iff : ∀ i, edge i = true ↔ 2*b*h i < h (i+1))
    (L s : ℕ) : checkWindow point edge L s = true ↔ Window h E b T L s := by
  simp only [checkWindow, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Nat.lt_succ_iff, point_iff, edge_iff, Window]

/-- An infinite family of returns at a fixed gap on an injective orbit
    triggers a curve certificate. This geometric implication is an input. -/
theorem check_progress {X : Type*} {x : ℕ → X} {height : X → ℝ}
    {E : ℕ → Prop} {b T M K : ℝ} {L d : ℕ}
    {component : Fin d → ℕ → Prop} {curveCheck : ℕ → ℕ → Bool} {point edge : ℕ → Bool}
    (hb : 1 ≤ b) (hT : 0 ≤ T) (hM : M ≤ T)
    (recurrence : ∀ i : ℕ, ¬ E i →
      (4*b+2)*height (x (i+1)) - M ≤ height (x (i+2))+b*height (x i))
    (cover : ∀ i : ℕ, E i → ∃ c : Fin d, component c i)
    (detect : Function.Injective x → ∀ c : Fin d, ∀ j : ℕ, 0 < j →
      {i : ℕ | component c i ∧ component c (i+j)}.Infinite →
      ∃ i : ℕ, curveCheck i j = true)
    (northcott : ∀ t : ℝ, {p : X | height p ≤ t}.Finite)
    (hK : 1 ≤ K) (bound : ∀ i : ℕ, height (x (i+1)) ≤ K*(height (x i)+1))
    (point_iff : ∀ i, point i = true ↔ ¬ E i ∧ T < height (x i))
    (edge_iff : ∀ i, edge i = true ↔ 2*b*height (x i) < height (x (i+1))) :
    Function.Injective x → (∀ i j, 0 < j → curveCheck i j ≠ true) →
    ∃ s, checkWindow point edge L s = true := by
  intro inj absent
  have returns : ∀ c : Fin d, ∀ j : ℕ, 0 < j →
      {i : ℕ | component c i ∧ component c (i+j)}.Finite := by
    intro c j hj
    by_contra infinite
    obtain ⟨i, yes⟩ := detect inj c j hj infinite
    exact absent i j hj yes
  have high := northcott_tail inj northcott
  obtain ⟨N, large⟩ := high 1
  have ratio : ∀ i : ℕ, N ≤ i → height (x (i+1)) ≤ 2*K*height (x i) := by
    intro i hi
    calc
      _ ≤ K*(height (x i)+1) := bound i
      _ ≤ K*(height (x i)+height (x i)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (large i hi).le) (zero_le_one.trans hK)
      _ = 2*K*height (x i) := by ring
  obtain ⟨s, cert⟩ := window_exists (h := height ∘ x) (L := L) (K := 2*K) hb hT hM
    recurrence cover returns high (by linarith only [hK]) ratio
  exact ⟨s, (checkWindow_iff (h := height ∘ x) point_iff edge_iff L s).mpr cert⟩

/-- The discrete solver for one residue sequence. In addition to the height and
    geometric inputs, the curve branch must supply correct lists on its residues. -/
theorem solve_with_growth_correct {X : Type*} [DecidableEq X] {x : ℕ → X}
    {height : X → ℝ} {B C : ℝ}
    {E : ℕ → Prop} {b T M K : ℝ} {L d : ℕ}
    {component : Fin d → ℕ → Prop} {curveCheck : ℕ → ℕ → Bool} {point edge : ℕ → Bool}
    (hb : 1 ≤ b) (hT : 0 ≤ T) (hM : M ≤ T)
    (recurrence : ∀ i : ℕ, ¬ E i →
      (4*b+2)*height (x (i+1)) - M ≤ height (x (i+2))+b*height (x i))
    (cover : ∀ i : ℕ, E i → ∃ c : Fin d, component c i)
    (detect : Function.Injective x → ∀ c : Fin d, ∀ j : ℕ, 0 < j →
      {i : ℕ | component c i ∧ component c (i+j)}.Infinite →
      ∃ i : ℕ, curveCheck i j = true)
    (northcott : ∀ t : ℝ, {p : X | height p ≤ t}.Finite)
    (hK : 1 ≤ K) (bound : ∀ i : ℕ, height (x (i+1)) ≤ K*(height (x i)+1))
    (point_iff : ∀ i, point i = true ↔ ¬ E i ∧ T < height (x i))
    (edge_iff : ∀ i, edge i = true ↔ 2*b*height (x i) < height (x (i+1)))
    (hC : C ≤ T) (hL : 0 < L) (hgap : B+1 ≤ (2*b)^L)
    (endpoint : ∀ i : ℕ, E (i+L) → height (x (i+L)) ≤ B*height (x i)+C)
    (hit : X → Bool) (inside : ∀ i, hit (x i) = true → E i)
    (step : ∀ i j, x i = x j → x (i+1) = x (j+1))
    (curveSolver : ℕ → ℕ → ℕ → List (ℕ × ℕ))
    (curveSafe : ∀ i j, 0 < j → curveCheck i j = true →
      ∀ r < j, ∀ m, Algo.Covers (curveSolver i j r) m ↔ hit (x (i+r+j*m)) = true)
    (n : ℕ) :
    Algo.Covers (Algo.solveOrbit x hit curveCheck (checkWindow point edge L) curveSolver
      (check_progress (x := x) (height := height) (L := L) hb hT hM recurrence
        cover detect northcott hK bound point_iff edge_iff)) n ↔ hit (x n) = true := by
  refine Algo.solveOrbit_correct x hit curveCheck (checkWindow point edge L) curveSolver
    (check_progress (x := x) (height := height) (L := L) hb hT hM recurrence
      cover detect northcott hK bound point_iff edge_iff) step ?_ curveSafe n
  intro s passed m hm visit
  have cert := (checkWindow_iff (h := height ∘ x) point_iff edge_iff L s).mp passed
  exact window_sound (h := height ∘ x) hb hT hM hC hL hgap recurrence endpoint cert
    m hm (inside m visit)

end Q476.Growth
