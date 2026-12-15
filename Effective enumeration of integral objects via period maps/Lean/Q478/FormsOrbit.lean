import Mathlib.Data.List.Pairwise

namespace Q478.Forms

variable {α : Type*} (R : α → α → Prop) [DecidableRel R]

/-- Keep the last occurrence of each class, given a decision procedure
for the orbit relation on the enumerated families. -/
def orbitReps : List α → List α
  | [] => []
  | x :: xs =>
    let ys := orbitReps xs
    if ys.any (fun y => decide (R x y)) then ys else x :: ys

theorem orbitReps_subset (xs : List α) : orbitReps R xs ⊆ xs := by
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro y hy
    simp only [orbitReps] at hy
    split at hy
    · exact List.mem_cons_of_mem _ (ih hy)
    · rcases List.mem_cons.mp hy with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

theorem orbitReps_pairwise (xs : List α) :
    (orbitReps R xs).Pairwise (fun a b => ¬ R a b) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [orbitReps]
    split
    · exact ih
    · rename_i h
      refine List.pairwise_cons.mpr ⟨?_, ih⟩
      intro y hy hxy
      exact h (List.any_eq_true.mpr ⟨y, hy, decide_eq_true hxy⟩)

theorem orbitReps_cover (h : Equivalence R) (xs : List α) {x : α} (hx : x ∈ xs) :
    ∃ y ∈ orbitReps R xs, R x y := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [orbitReps]
    rcases List.mem_cons.mp hx with rfl | hx
    · split
      · rename_i he
        obtain ⟨y, hy, hr⟩ := List.any_eq_true.mp he
        exact ⟨y, hy, of_decide_eq_true hr⟩
      · exact ⟨_, List.mem_cons_self, h.refl _⟩
    · obtain ⟨y, hy, hr⟩ := ih hx
      split
      · exact ⟨y, hy, hr⟩
      · exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩

private theorem orbit_pairwise_eq (h : Equivalence R) (ys : List α)
    (hp : ys.Pairwise (fun a b => ¬ R a b)) {a b : α}
    (ha : a ∈ ys) (hb : b ∈ ys) (hab : R a b) : a = b := by
  induction ys with
  | nil => simp at ha
  | cons y ys ih =>
    obtain ⟨hy, ht⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp ha with rfl | haTail
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · rfl
      · exact (hy _ hbTail hab).elim
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact (hy _ haTail (h.symm hab)).elim
      · exact ih ht haTail hbTail

theorem orbitReps_unique (h : Equivalence R) (xs : List α) {x : α} (hx : x ∈ xs) :
    ∃! y, y ∈ orbitReps R xs ∧ R x y := by
  obtain ⟨y, hy, hxy⟩ := orbitReps_cover R h xs hx
  refine ⟨y, ⟨hy, hxy⟩, ?_⟩
  intro z hz
  exact orbit_pairwise_eq R h _ (orbitReps_pairwise R xs) hz.1 hy
    (h.trans (h.symm hz.2) hxy)

end Q478.Forms
