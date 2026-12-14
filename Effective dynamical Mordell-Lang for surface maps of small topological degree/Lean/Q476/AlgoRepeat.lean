import Mathlib

/-! Repeated states in the searches of §§6–7. The transition is only
required to be deterministic along the given sequence. -/

namespace Q476.Algo

variable {α : Type*}

theorem exists_repeat_of_not_injective (x : ℕ → α) (h : ¬ Function.Injective x) :
    ∃ i d : ℕ, 0 < d ∧ x i = x (i + d) := by
  by_contra hnone
  apply h
  intro i j heq
  rcases lt_trichotomy i j with hij | hij | hji
  · exfalso
    refine hnone ⟨i, j - i, Nat.sub_pos_of_lt hij, ?_⟩
    rw [Nat.add_sub_of_le hij.le]
    exact heq
  · exact hij
  · exfalso
    refine hnone ⟨j, i - j, Nat.sub_pos_of_lt hji, ?_⟩
    rw [Nat.add_sub_of_le hji.le]
    exact heq.symm

/-- At stage j only earlier positions are compared to the current state. -/
def repeatIndices [DecidableEq α] (x : ℕ → α) (j : ℕ) : Finset ℕ :=
  (Finset.range j).filter (fun i => x i = x j)

theorem mem_repeatIndices_iff [DecidableEq α] (x : ℕ → α) (i j : ℕ) :
    i ∈ repeatIndices x j ↔ i < j ∧ x i = x j := by
  simp only [repeatIndices, Finset.mem_filter, Finset.mem_range]

theorem repeat_detected_iff [DecidableEq α] (x : ℕ → α) :
    (∃ j, (repeatIndices x j).Nonempty) ↔ ¬ Function.Injective x := by
  constructor
  · rintro ⟨j, i, hi⟩ hinj
    obtain ⟨hij, heq⟩ := (mem_repeatIndices_iff x i j).mp hi
    exact hij.ne (hinj heq)
  · intro h
    obtain ⟨i, d, hd, hrep⟩ := exists_repeat_of_not_injective x h
    exact ⟨i + d, i, (mem_repeatIndices_iff x i (i + d)).mpr ⟨by omega, hrep⟩⟩

theorem repeat_shift (x : ℕ → α)
    (step : ∀ i j, x i = x j → x (i + 1) = x (j + 1))
    (i j : ℕ) (heq : x i = x j) (r : ℕ) :
    x (i + r) = x (j + r) := by
  induction r with
  | zero => exact heq
  | succ r ih => exact step (i + r) (j + r) ih

theorem repeat_periodic (x : ℕ → α)
    (step : ∀ i j, x i = x j → x (i + 1) = x (j + 1))
    (i d : ℕ) (hrep : x i = x (i + d)) (r t : ℕ) :
    x (i + r + d * t) = x (i + r) := by
  induction t with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]
  | succ t ih =>
    calc
      x (i + r + d * (t + 1)) = x (i + d + (r + d * t)) := by
        rw [Nat.mul_succ]
        apply congrArg x
        ac_rfl
      _ = x (i + (r + d * t)) := (repeat_shift x step i (i + d) hrep (r + d * t)).symm
      _ = x (i + r) := by
        rw [← Nat.add_assoc]
        exact ih

/-- Every positive return time works, including multiples of a shorter period. -/
theorem repeat_hit_iff (x : ℕ → α)
    (step : ∀ i j, x i = x j → x (i + 1) = x (j + 1))
    (i d : ℕ) (hd : 0 < d) (hrep : x i = x (i + d))
    (hit : α → Bool) (n : ℕ) :
    hit (x n) = true ↔ (n < i ∧ hit (x n) = true) ∨
      ∃ r < d, hit (x (i + r)) = true ∧ ∃ t : ℕ, n = i + r + d * t := by
  constructor
  · intro hn
    rcases lt_or_ge n i with hlt | hle
    · exact Or.inl ⟨hlt, hn⟩
    · have hdecomp : n = i + (n - i) % d + d * ((n - i) / d) := by
        rw [Nat.add_assoc, Nat.mod_add_div, Nat.add_sub_of_le hle]
      refine Or.inr ⟨(n - i) % d, Nat.mod_lt _ hd, ?_, (n - i) / d, hdecomp⟩
      rw [hdecomp, repeat_periodic x step i d hrep] at hn
      exact hn
  · rintro (⟨_, hn⟩ | ⟨r, _, hr, t, hnt⟩)
    · exact hn
    · rw [hnt, repeat_periodic x step i d hrep]
      exact hr

/-- Store the prefix hits and the offsets of the progressions separately. -/
def repeatOutput (x : ℕ → α) (i d : ℕ) (hit : α → Bool) : Finset ℕ × Finset ℕ :=
  ((Finset.range i).filter (fun n => hit (x n) = true),
   (Finset.range d).filter (fun r => hit (x (i + r)) = true))

theorem repeatOutput_spec (x : ℕ → α)
    (step : ∀ i j, x i = x j → x (i + 1) = x (j + 1))
    (i d : ℕ) (hd : 0 < d) (hrep : x i = x (i + d))
    (hit : α → Bool) (n : ℕ) :
    hit (x n) = true ↔ n ∈ (repeatOutput x i d hit).1 ∨
      ∃ r ∈ (repeatOutput x i d hit).2, ∃ t : ℕ, n = i + r + d * t := by
  simpa only [repeatOutput, Finset.mem_filter, Finset.mem_range, and_assoc] using
    repeat_hit_iff x step i d hd hrep hit n

end Q476.Algo
