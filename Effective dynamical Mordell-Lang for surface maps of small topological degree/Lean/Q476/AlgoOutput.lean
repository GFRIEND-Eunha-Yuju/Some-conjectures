import Mathlib

/-! Output operations for the orbit hitting algorithm in Sections 6 and 7. -/

namespace Q476.Algo

/-- A pair gives the first term and common difference of a progression.
Zero common difference encodes a single time. -/
def Covers (a : List (ℕ × ℕ)) (n : ℕ) : Prop :=
  ∃ p ∈ a, ∃ t : ℕ, n = p.1 + p.2 * t

def allTimes : List (ℕ × ℕ) := [(0, 1)]

/-- Test exactly the indices strictly before the certified tail. -/
def hitPrefix (hit : ℕ → Bool) (s : ℕ) : List (ℕ × ℕ) :=
  ((List.range s).filter hit).map (fun i => (i, 0))

/-- Translate a suborbit's output back to the original indices. -/
def lift (a : List (ℕ × ℕ)) (r k : ℕ) : List (ℕ × ℕ) :=
  a.map (fun p => (r + k * p.1, k * p.2))

theorem covers_nil (n : ℕ) : ¬ Covers [] n := by
  simp [Covers]

theorem covers_singleton (r k n : ℕ) :
    Covers [(r, k)] n ↔ ∃ t : ℕ, n = r + k * t := by
  simp [Covers]

theorem covers_point (r n : ℕ) : Covers [(r, 0)] n ↔ n = r := by
  simp [covers_singleton]

theorem covers_allTimes (n : ℕ) : Covers allTimes n := by
  exact (covers_singleton 0 1 n).mpr ⟨n, by simp⟩

theorem covers_append (a b : List (ℕ × ℕ)) (n : ℕ) :
    Covers (a ++ b) n ↔ Covers a n ∨ Covers b n := by
  unfold Covers
  constructor
  · rintro ⟨p, hp, ht⟩
    rcases List.mem_append.mp hp with ha | hb
    · exact Or.inl ⟨p, ha, ht⟩
    · exact Or.inr ⟨p, hb, ht⟩
  · rintro (⟨p, ha, ht⟩ | ⟨p, hb, ht⟩)
    · exact ⟨p, List.mem_append.mpr (Or.inl ha), ht⟩
    · exact ⟨p, List.mem_append.mpr (Or.inr hb), ht⟩

theorem covers_flatMap {α : Type*} (indices : List α) (outputs : α → List (ℕ × ℕ))
    (n : ℕ) :
    Covers (indices.flatMap outputs) n ↔ ∃ i ∈ indices, Covers (outputs i) n := by
  unfold Covers
  constructor
  · rintro ⟨p, hp, ht⟩
    obtain ⟨i, hi, hpi⟩ := List.mem_flatMap.mp hp
    exact ⟨i, hi, p, hpi, ht⟩
  · rintro ⟨i, hi, p, hpi, ht⟩
    exact ⟨p, List.mem_flatMap.mpr ⟨i, hi, hpi⟩, ht⟩

theorem covers_hitPrefix (hit : ℕ → Bool) (s n : ℕ) :
    Covers (hitPrefix hit s) n ↔ n < s ∧ hit n = true := by
  unfold Covers hitPrefix
  constructor
  · rintro ⟨p, hp, t, hn⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    obtain ⟨his, hhit⟩ := List.mem_filter.mp hi
    have hni : n = i := by simpa using hn
    exact hni.symm ▸ And.intro (List.mem_range.mp his) hhit
  · rintro ⟨hs, hhit⟩
    refine ⟨(n, 0), List.mem_map.mpr ⟨n, ?_, rfl⟩, 0, rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hs, hhit⟩

theorem covers_lift (a : List (ℕ × ℕ)) (r k n : ℕ) :
    Covers (lift a r k) n ↔ ∃ m : ℕ, Covers a m ∧ n = r + k * m := by
  unfold Covers lift
  constructor
  · rintro ⟨p, hp, t, hn⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    refine ⟨q.1 + q.2 * t, ⟨q, hq, t, rfl⟩, ?_⟩
    simpa only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc] using hn
  · rintro ⟨m, ⟨q, hq, t, rfl⟩, hn⟩
    refine ⟨(r + k * q.1, k * q.2), List.mem_map.mpr ⟨q, hq, rfl⟩, t, ?_⟩
    simpa only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc] using hn

end Q476.Algo
