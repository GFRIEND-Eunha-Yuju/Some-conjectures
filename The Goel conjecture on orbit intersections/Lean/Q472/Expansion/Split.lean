import Mathlib

/-!
Section 3. Split a vector over the distinct active eigenvalues.
The terminal power search takes a vanishing bound and equality on vectors.
The decomposition over ℂ uses Mathlib's spanning theorem. Computing the
primary components over an effective splitting field is a separate step.
-/

namespace Q472.Expansion.Split

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Search downwards from a known vanishing power. -/
def terminalIndex [DecidableEq V] (f : ℕ → V) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if f k = 0 then terminalIndex f k else k

theorem terminalIndex_spec [DecidableEq V] (f : ℕ → V)
    (hf : f 0 ≠ 0) (n : ℕ) (hn : f n = 0) :
    f (terminalIndex f n) ≠ 0 ∧ f (terminalIndex f n + 1) = 0 := by
  induction n with
  | zero =>
    exact (hf hn).elim
  | succ k ih =>
    by_cases hk : f k = 0
    · rw [terminalIndex, if_pos hk]
      exact ih hk
    · rw [terminalIndex, if_neg hk]
      exact ⟨hk, hn⟩

/-- A finite decomposition with vanishing bounds suffices, even in an
infinite-dimensional ambient space. -/
theorem active_decomposition (A : Module.End ℂ V) (x : V)
    (t : Finset ℂ) (z : ℂ → V) (hsum : x = ∑ a ∈ t, z a)
    (hvan : ∀ a ∈ t, ∃ n : ℕ, ((A - a • 1) ^ n) (z a) = 0) :
    ∃ (s : Finset ℂ) (y : ℂ → V) (d : ℂ → ℕ),
      x = ∑ a ∈ s, y a ∧ ∀ a ∈ s, y a ≠ 0 ∧
        ((A - a • 1) ^ d a) (y a) ≠ 0 ∧
        ((A - a • 1) ^ (d a + 1)) (y a) = 0 := by
  classical
  have bounds : ∀ a : ℂ, ∃ n : ℕ, a ∈ t → ((A - a • 1) ^ n) (z a) = 0 := by
    intro a
    by_cases ha : a ∈ t
    · obtain ⟨n, hn⟩ := hvan a ha
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose n hn using bounds
  refine ⟨t.filter (fun a => z a ≠ 0), z,
    fun a => terminalIndex (fun k => ((A - a • 1) ^ k) (z a)) (n a), ?_, ?_⟩
  · refine hsum.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro a ha ha'
    by_contra hne
    exact ha' (Finset.mem_filter.mpr ⟨ha, hne⟩)
  · intro a ha
    obtain ⟨hat, hne⟩ := Finset.mem_filter.mp ha
    refine ⟨hne, terminalIndex_spec (fun k => ((A - a • 1) ^ k) (z a)) ?_ (n a) (hn a hat)⟩
    simpa using hne

/-- The finite support indexes distinct eigenvalues. It may be empty
when the input vector is zero. -/
theorem primary_decomposition [FiniteDimensional ℂ V]
    (A : Module.End ℂ V) (x : V) :
    ∃ (s : Finset ℂ) (y : ℂ → V) (d : ℂ → ℕ),
      x = ∑ a ∈ s, y a ∧ ∀ a ∈ s, y a ≠ 0 ∧
        ((A - a • 1) ^ d a) (y a) ≠ 0 ∧
        ((A - a • 1) ^ (d a + 1)) (y a) = 0 := by
  classical
  have hx : x ∈ ⨆ a : ℂ, A.maxGenEigenspace a := by
    rw [A.iSup_maxGenEigenspace_eq_top]
    simp
  obtain ⟨z, hz, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hx
  refine active_decomposition A x z.support (fun a => z a) ?_ ?_
  · first | exact hsum.symm | exact hsum
  · intro a _
    exact (A.mem_maxGenEigenspace a (z a)).mp (hz a)

end Q472.Expansion.Split
