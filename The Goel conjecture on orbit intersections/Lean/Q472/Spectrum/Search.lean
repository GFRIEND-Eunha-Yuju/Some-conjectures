import Q472.Spectrum.Verify

/-!
Search for a primary decomposition using finite tables. The existence proof
justifies termination. Actual search uses only the supplied encodings and
decidable field operations. A further test may impose separation of roots.
-/

namespace Q472.Spectrum.Search

abbrev Table (K : Type*) (ι : Type*) := List (K × (ι → K) × ℕ)

variable {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

def roots : Table K ι → Finset K
  | [] => ∅
  | row :: rows => insert row.1 (roots rows)

/-- The first matching row wins. Repetitions in decoded tables are harmless. -/
def lookup (a : K) : Table K ι → (ι → K) × ℕ
  | [] => (0, 0)
  | row :: rows => if a = row.1 then row.2 else lookup a rows

def vectors (t : Table K ι) (a : K) : ι → K := (lookup a t).1

def indices (t : Table K ι) (a : K) : ℕ := (lookup a t).2

theorem represent (s : Finset K) (x : K → ι → K) (d : K → ℕ) :
    ∃ t : Table K ι, roots t = s ∧
      ∀ a ∈ s, vectors t a = x a ∧ indices t a = d a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], rfl, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨t, ht, h⟩ := ih
    refine ⟨(a, x a, d a) :: t, ?_, ?_⟩
    · change insert a (roots t) = insert a s
      rw [ht]
    · intro b hb
      by_cases hba : b = a
      · subst b
        simp [vectors, indices, lookup]
      · simpa only [vectors, indices, lookup, if_neg hba] using
          h b ((Finset.mem_insert.mp hb).resolve_left hba)

variable (A : Matrix ι ι K) (z : ι → K) (test : Finset K → Bool)

def accepts (t : Table K ι) : Bool :=
  Verify.check A z (roots t) (vectors t) (indices t) && test (roots t)

theorem exists_table
    (h : ∃ s x d, Verify.check A z s x d = true ∧ test s = true) :
    ∃ t : Table K ι, accepts A z test t = true := by
  obtain ⟨s, x, d, hok, htest⟩ := h
  obtain ⟨t, ht, hagree⟩ := represent s x d
  refine ⟨t, ?_⟩
  rw [accepts, Bool.and_eq_true, ht, Verify.check_iff]
  obtain ⟨hz, hc⟩ := (Verify.check_iff A z s x d).mp hok
  refine ⟨⟨?_, ?_⟩, htest⟩
  · exact hz.trans (Finset.sum_congr rfl fun a ha => (hagree a ha).1.symm)
  · intro a ha
    rw [(hagree a ha).1, (hagree a ha).2]
    exact hc a ha

def decodeTable (K : Type*) (ι : Type*) [Encodable K] [Encodable (ι → K)]
    (n : ℕ) : Table K ι :=
  (Encodable.decode n : Option (Table K ι)).getD []

variable [Encodable K] [Encodable (ι → K)]

theorem exists_code
    (h : ∃ s x d, Verify.check A z s x d = true ∧ test s = true) :
    ∃ n : ℕ, accepts A z test (decodeTable K ι n) = true := by
  obtain ⟨t, ht⟩ := exists_table A z test h
  refine ⟨Encodable.encode t, ?_⟩
  rw [decodeTable, Encodable.encodek]
  exact ht

def findWith (h : ∃ s x d, Verify.check A z s x d = true ∧ test s = true) :
    Table K ι :=
  decodeTable K ι (Nat.find (exists_code A z test h))

theorem findWith_spec
    (h : ∃ s x d, Verify.check A z s x d = true ∧ test s = true) :
    Verify.check A z (roots (findWith A z test h)) (vectors (findWith A z test h))
        (indices (findWith A z test h)) = true ∧
      test (roots (findWith A z test h)) = true := by
  have hn : accepts A z test (findWith A z test h) = true :=
    Nat.find_spec (exists_code A z test h)
  simpa only [accepts, Bool.and_eq_true] using hn

private theorem trivial_test (h : ∃ s x d, Verify.check A z s x d = true) :
    ∃ s x d, Verify.check A z s x d = true ∧ true = true := by
  obtain ⟨s, x, d, ht⟩ := h
  exact ⟨s, x, d, ht, rfl⟩

def findTable (h : ∃ s x d, Verify.check A z s x d = true) : Table K ι :=
  findWith A z (fun _ => true) (trivial_test A z h)

theorem findTable_spec (h : ∃ s x d, Verify.check A z s x d = true) :
    Verify.check A z (roots (findTable A z h)) (vectors (findTable A z h))
      (indices (findTable A z h)) = true :=
  (findWith_spec A z (fun _ => true) (trivial_test A z h)).1

end Q472.Spectrum.Search
