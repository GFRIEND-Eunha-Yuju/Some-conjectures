import Mathlib

/-!
Enumeration for the relation-lattice step in Section 5. The caller supplies
a Boolean test and a proof that at least one presentation passes. The rank,
prime, multiplier and both integer tables are searched together. In particular
the search never waits for certificates of a prescribed rank to exist.
-/

namespace Q472.Presentation.Enumerate

/-- Fields in order are r, p, D, columns and witnesses. -/
abbrev Cert (s : ℕ) :=
  Σ r : ℕ, ℕ × ℕ × (Fin r → Fin s → ℤ) × (Fin s → Fin r → ℤ)

/-- The standard encodings of dependent pairs and finite vectors are
computable. Unused codes repeat a fixed rank-zero candidate, subject to
the same test as every other candidate. -/
def candidate (s n : ℕ) : Cert s :=
  (Encodable.decode (α := Cert s) n).getD ⟨0, 0, 0, fun _ _ => 0, fun _ _ => 0⟩

theorem candidate_encode {s : ℕ} (c : Cert s) :
    candidate s (Encodable.encode c) = c := by
  simp [candidate, Encodable.encodek]

theorem exists_code {s : ℕ} (test : Cert s → Bool) (h : ∃ c, test c = true) :
    ∃ n, test (candidate s n) = true := by
  obtain ⟨c, hc⟩ := h
  exact ⟨Encodable.encode c, by rw [candidate_encode, hc]⟩

/-- The existence proof justifies termination. The search uses only the test. -/
def select {s : ℕ} (test : Cert s → Bool) (h : ∃ c, test c = true) : Cert s :=
  candidate s (Nat.find (exists_code test h))

theorem select_spec {s : ℕ} (test : Cert s → Bool) (h : ∃ c, test c = true) :
    test (select test h) = true :=
  Nat.find_spec (exists_code test h)

end Q472.Presentation.Enumerate
