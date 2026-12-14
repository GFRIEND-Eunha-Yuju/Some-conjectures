import Q472.Encoding.Avoid

/-!
The coefficient set depends only on the number of tests. At each coordinate
the avoidance lemma preserves all previous nonzero sums and detects any
new nonzero entry. Thus the same finite grid works for every input family.
-/

namespace Q472.Encoding.Pool

variable {K S ι : Type*} [Field K] [CharZero K] [Fintype S]

theorem exists_weight_on (v : S → ι → K) (b : Finset ι) :
    ∃ w : ι → K, (∀ i ∈ b, w i ∈ Avoid.candidates K S) ∧
      ∀ s, (∑ i ∈ b, v s i * w i) = 0 ↔ ∀ i ∈ b, v s i = 0 := by
  classical
  induction b using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ?_, ?_⟩ <;> simp
  | @insert k b hk ih =>
    obtain ⟨w, hw, hzero⟩ := ih
    obtain ⟨t, ht, hgood⟩ := Avoid.exists_good
      (fun s : S => ∑ i ∈ b, v s i * w i) (fun s => v s k)
    have hold : ∀ i ∈ b, Function.update w k t i = w i := by
      intro i hi
      have hne : i ≠ k := by
        rintro rfl
        exact hk hi
      rw [Function.update_of_ne hne]
    refine ⟨Function.update w k t, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | h
      · rw [Function.update_self]
        exact ht
      · rw [hold i h]
        exact hw i h
    · intro s
      have hsum : (∑ i ∈ b, v s i * Function.update w k t i) =
          ∑ i ∈ b, v s i * w i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hold i hi]
      rw [Finset.sum_insert hk, Function.update_self, hsum, mul_comm (v s k) t,
        add_comm (t * v s k), hgood s, hzero s]
      constructor
      · rintro ⟨hb, hkzero⟩ i hi
        rcases Finset.mem_insert.mp hi with rfl | h
        · exact hkzero
        · exact hb i h
      · intro h
        exact ⟨fun i hi => h i (Finset.mem_insert.mpr (Or.inr hi)),
          h k (Finset.mem_insert_self _ _)⟩

/-- A single bounded weight vector reflects vanishing for all the tests. -/
theorem exists_weight [Fintype ι] (v : S → ι → K) :
    ∃ w : ι → K, (∀ i, w i ∈ Avoid.candidates K S) ∧
      ∀ s, (∑ i, v s i * w i) = 0 ↔ v s = 0 := by
  obtain ⟨w, hw, hzero⟩ := exists_weight_on v Finset.univ
  refine ⟨w, fun i => hw i (Finset.mem_univ i), ?_⟩
  intro s
  rw [hzero s]
  constructor
  · intro h
    exact funext fun i => h i (Finset.mem_univ i)
  · intro h i _
    exact congrFun h i

end Q472.Encoding.Pool
