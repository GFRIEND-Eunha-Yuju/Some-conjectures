import Mathlib

/-!
Enumerate the bounded integer weights on a supplied coordinate list.
Repeated coordinates are allowed. The maximum over this list removes
the need to select a separating projection in advance.
-/

namespace Q472.Encoding.Enumerate

variable {ι : Type*} [DecidableEq ι]

def weights (count : ℕ) (coords : List ι) : List (ι → ℕ) :=
  match coords with
  | [] => [fun _ => 0]
  | i :: is => (weights count is).flatMap fun u =>
      (List.range (2 ^ count + 1)).map fun a => Function.update u i a

private theorem exists_extension (count : ℕ) (coords : List ι) (w : ι → ℕ)
    (hw : ∀ i, w i < 2 ^ count + 1) :
    ∃ u ∈ weights count coords, ∀ i ∈ coords, u i = w i := by
  induction coords with
  | nil => exact ⟨fun _ => 0, by simp [weights], by simp⟩
  | cons i is ih =>
    obtain ⟨u, hu, heq⟩ := ih
    refine ⟨Function.update u i (w i), ?_, ?_⟩
    · rw [weights]
      exact List.mem_flatMap.mpr ⟨u, hu,
        List.mem_map.mpr ⟨w i, List.mem_range.mpr (hw i), rfl⟩⟩
    · intro j hj
      by_cases h : j = i
      · subst j
        simp
      · rw [Function.update_of_ne h]
        exact heq j ((List.mem_cons.mp hj).resolve_left h)

theorem mem_weights (count : ℕ) (coords : List ι) (hcoords : ∀ i, i ∈ coords)
    (w : ι → ℕ) (hw : ∀ i, w i < 2 ^ count + 1) :
    w ∈ weights count coords := by
  obtain ⟨u, hu, heq⟩ := exists_extension count coords w hw
  have h : u = w := funext fun i => heq i (hcoords i)
  exact h ▸ hu

def scanBound (count : ℕ) (coords : List ι) (estimate : (ι → ℕ) → ℕ) : ℕ :=
  (weights count coords).foldr (fun w b => max (estimate w) b) 0

private theorem fold_le_iff {α : Type*} (xs : List α) (f : α → ℕ) (b : ℕ) :
    xs.foldr (fun x r => max (f x) r) 0 ≤ b ↔ ∀ x ∈ xs, f x ≤ b := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [max_le_iff, ih]

theorem le_scanBound (count : ℕ) (coords : List ι) (estimate : (ι → ℕ) → ℕ)
    (w : ι → ℕ) (hw : w ∈ weights count coords) :
    estimate w ≤ scanBound count coords estimate := by
  exact (fold_le_iff (weights count coords) estimate (scanBound count coords estimate)).mp
    le_rfl w hw

theorem scanBound_mono (count : ℕ) (coords : List ι) (f g : (ι → ℕ) → ℕ)
    (h : ∀ w ∈ weights count coords, f w ≤ g w) :
    scanBound count coords f ≤ scanBound count coords g := by
  apply (fold_le_iff (weights count coords) f (scanBound count coords g)).mpr
  intro w hw
  exact le_trans (h w hw) (le_scanBound count coords g w hw)

end Q472.Encoding.Enumerate
