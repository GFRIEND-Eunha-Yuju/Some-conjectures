import Mathlib

/-! A finite dual witness for failure to solve a linear system with
finitely many columns and an arbitrary set of rows. -/
namespace Q474.Arithmetic
variable {K α : Type*} [Field K]

def sample (s : List (α × K)) (f : α → K) : K :=
  (s.map fun t => t.2 * f t.1).sum

theorem sample_cons (t : α × K) (s : List (α × K)) (f : α → K) :
    sample (t :: s) f = t.2 * f t.1 + sample s f := by
  simp only [sample, List.map_cons, List.sum_cons]

theorem sample_zero (s : List (α × K)) : sample s (0 : α → K) = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [sample_cons, ih]

theorem sample_add (s : List (α × K)) (f g : α → K) :
    sample s (f + g) = sample s f + sample s g := by
  induction s with
  | nil => simp [sample]
  | cons a s ih =>
    rw [sample_cons, sample_cons, sample_cons, Pi.add_apply, ih]
    ring

theorem sample_smul (s : List (α × K)) (a : K) (f : α → K) :
    sample s (a • f) = a * sample s f := by
  induction s with
  | nil => simp [sample]
  | cons z s ih =>
    rw [sample_cons, sample_cons, Pi.smul_apply, smul_eq_mul, ih]
    ring

theorem sample_eliminate (s : List (α × K)) (f g : α → K) (k : α) :
    sample ((k, -(sample s f / f k)) :: s) g =
      sample s (g - (g k / f k) • f) := by
  rw [sample_cons, sub_eq_add_neg, ← neg_smul, sample_add, sample_smul]
  simp only [div_eq_mul_inv]
  ring

theorem separate_columns (W : Submodule K (α → K)) (columns : List (α → K))
    (hc : ∀ f ∈ columns, f ∈ W) (target : α → K) (ht : target ∉ W) :
    ∃ s : List (α × K), sample s target ≠ 0 ∧ ∀ f ∈ columns, sample s f = 0 := by
  classical
  suffices aux : ∀ n : ℕ, ∀ l : List (α → K), l.length = n → (∀ f ∈ l, f ∈ W) →
      ∀ u : α → K, u ∉ W →
        ∃ s : List (α × K), sample s u ≠ 0 ∧ ∀ f ∈ l, sample s f = 0 by
    exact aux _ columns rfl hc target ht
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hn hc target ht
    subst n
    cases l with
    | nil =>
      have he : ∃ k, target k ≠ 0 := by
        by_contra! h
        exact ht ((show target = 0 from funext h).symm ▸ W.zero_mem)
      obtain ⟨k, hk⟩ := he
      exact ⟨[(k,1)], by simpa [sample] using hk, by simp⟩
    | cons f l =>
      have hf := hc f List.mem_cons_self
      have hl : ∀ g ∈ l, g ∈ W := fun g hg => hc g (List.mem_cons_of_mem f hg)
      by_cases hz : f = 0
      · obtain ⟨s,hs,ha⟩ := ih l.length (by simp) l rfl hl target ht
        exact ⟨s,hs,List.forall_mem_cons.mpr ⟨hz.symm ▸ sample_zero s,ha⟩⟩
      have he : ∃ k, f k ≠ 0 := by
        by_contra! h
        exact hz (funext h)
      obtain ⟨k, hk⟩ := he
      let proj := fun g : α → K => g - (g k / f k) • f
      have hp : ∀ g ∈ l.map proj, g ∈ W := by
        intro g hg
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
        exact W.sub_mem (hl u hu) (W.smul_mem _ hf)
      have hbad : proj target ∉ W := by
        intro h
        have h' := W.add_mem h (W.smul_mem (target k / f k) hf)
        rw [show proj target = target - (target k / f k) • f from rfl, sub_add_cancel] at h'
        exact ht h'
      obtain ⟨s,hs,ha⟩ := ih l.length (by simp) (l.map proj) (by simp) hp _ hbad
      refine ⟨(k, -(sample s f / f k)) :: s, ?_, List.forall_mem_cons.mpr ⟨?_, ?_⟩⟩
      · rw [sample_eliminate]
        exact hs
      · rw [sample_eliminate, div_self hk, one_smul, sub_self, sample_zero]
      · intro g hg
        rw [sample_eliminate]
        exact ha _ (List.mem_map.mpr ⟨g,hg,rfl⟩)

end Q474.Arithmetic
