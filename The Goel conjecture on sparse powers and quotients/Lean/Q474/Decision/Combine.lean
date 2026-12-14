import Q474.Decision.Merge

namespace Q474.Decision
namespace PeriodicTable

/-- Evaluate only the finite prefix, with a constant rejecting tail. -/
def finiteOnly (c : ℕ) (test : ℕ → Bool) : PeriodicTable :=
  ⟨c, 1, (Finset.range c).filter (fun n => test n = true), ∅⟩

theorem finiteOnly_accept (c : ℕ) (test : ℕ → Bool) (n : ℕ) :
    (finiteOnly c test).accept n = true ↔ n < c ∧ test n = true := by
  by_cases h : n < c <;> simp [accept, finiteOnly, h]

def intersect (a b : PeriodicTable) : PeriodicTable :=
  tabulate (max a.cut b.cut) (a.period * b.period) (fun n => a.accept n && b.accept n)

theorem intersect_accept (a b : PeriodicTable) (ha : 0 < a.period) (hb : 0 < b.period)
    (n : ℕ) : (a.intersect b).accept n = (a.accept n && b.accept n) := by
  unfold intersect
  refine tabulate_correct (Nat.mul_pos ha hb) ?_ n
  intro i hi
  have hau := repeat_period a.step (le_trans (le_max_left _ _) hi) b.period
  have hbu := repeat_period b.step (le_trans (le_max_right _ _) hi) a.period
  rw [Nat.mul_comm b.period] at hbu
  exact congrArg₂ Bool.and hau hbu

/-- An empty list of places imposes no condition. -/
def allPlaces : List PeriodicTable → PeriodicTable
  | [] => ⟨0, 1, ∅, {0}⟩
  | a :: as => a.intersect (allPlaces as)

theorem allPlaces_pos (places : List PeriodicTable)
    (h : ∀ a ∈ places, 0 < a.period) : 0 < (allPlaces places).period := by
  induction places with
  | nil => exact Nat.zero_lt_one
  | cons a as ih =>
    exact Nat.mul_pos (h a (by simp)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem allPlaces_accept (places : List PeriodicTable)
    (h : ∀ a ∈ places, 0 < a.period) (n : ℕ) :
    (allPlaces places).accept n = true ↔ ∀ a ∈ places, a.accept n = true := by
  induction places with
  | nil => simp [allPlaces, accept, Nat.mod_one]
  | cons a as ih =>
    have h' : ∀ b ∈ as, 0 < b.period := fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [allPlaces, intersect_accept a _ (h a (by simp)) (allPlaces_pos _ h') n,
      Bool.and_eq_true, ih h']
    simp

/-- Check the denominator through an inclusive bound for its zeros. -/
def removeZeros (a : PeriodicTable) (bound : ℕ) (nonzero : ℕ → Bool) : PeriodicTable :=
  tabulate (max a.cut (bound + 1)) a.period (fun n => a.accept n && nonzero n)

theorem removeZeros_accept (a : PeriodicTable) (ha : 0 < a.period)
    {bound : ℕ} {nonzero : ℕ → Bool} (h : ∀ n, bound < n → nonzero n = true)
    (n : ℕ) :
    (a.removeZeros bound nonzero).accept n = (a.accept n && nonzero n) := by
  unfold removeZeros
  refine tabulate_correct ha ?_ n
  intro i hi
  have hc := le_trans (le_max_left _ _) hi
  have hb : bound < i := le_trans (le_max_right _ _) hi
  rw [a.step i hc, h _ (Nat.lt_of_lt_of_le hb (Nat.le_add_right _ _)), h i hb]

end PeriodicTable
end Q474.Decision
