import Q476.GeometricFormula

/-! Finite decisions compatible with a sequence of root equations.
Only the consistency proof uses the target field. -/

namespace Q476.Algo.Closure

open MvPolynomial FiniteVariables GeometricSearch Filter

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def Valid (G : ℕ → PolyExpr ℕ K) (x : ℕ → L) : Prop :=
  ∀ n, aeval x (G n).toMv = 0

private def cutoff (c : Clause ℕ K) : ℕ :=
  (variableList (c.zeros ++ c.nonzeros)).foldr (fun i n => max (i + 1) n) 0

private theorem below_cutoff (c : Clause ℕ K) (p : PolyExpr ℕ K)
    (hp : p ∈ c.zeros ++ c.nonzeros) (i : ℕ) (hi : i ∈ occurrences p) :
    i < cutoff c := by
  have bound (s : List ℕ) (h : i ∈ s) :
      i < s.foldr (fun j n => max (j + 1) n) 0 := by
    induction s with
    | nil => simp at h
    | cons j s ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hs
      · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      · exact lt_of_lt_of_le (ih hs) (le_max_right _ _)
  exact bound _ (List.mem_flatMap.mpr ⟨p, hp, hi⟩)

private def withRoots (G : ℕ → PolyExpr ℕ K) (c : Clause ℕ K) : Clause ℕ K :=
  ⟨c.zeros ++ (List.range (cutoff c)).map G, c.nonzeros⟩

variable [Encodable K] [CharZero K] [DecidableEq K]

def possible (G : ℕ → PolyExpr ℕ K) (c : Clause ℕ K) : Bool :=
  feasible (constraints (withRoots G c))

variable [IsAlgClosed L]

theorem possible_iff (G : ℕ → PolyExpr ℕ K)
    (extend : ∀ (n : ℕ) (x : ℕ → L), (∀ i < n, aeval x (G i).toMv = 0) →
      ∃ y : ℕ → L, Valid G y ∧ ∀ i < n, y i = x i)
    (c : Clause ℕ K) :
    possible G c = true ↔ ∃ x : ℕ → L, Valid G x ∧ HoldsOver c x := by
  rw [possible, clause_iff (L := L)]
  constructor
  · rintro ⟨x, hz, hn⟩
    have roots (i : ℕ) (hi : i < cutoff c) : aeval x (G i).toMv = 0 :=
      hz _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))
    obtain ⟨y, hy, agree⟩ := extend (cutoff c) x roots
    have same (p : PolyExpr ℕ K) (hp : p ∈ c.zeros ++ c.nonzeros) :
        aeval y p.toMv = aeval x p.toMv :=
      eval_agree p y x fun i hi => agree i (below_cutoff c p hp i hi)
    refine ⟨y, hy, ?_, ?_⟩
    · intro p hp
      rw [same p (List.mem_append.mpr (.inl hp))]
      exact hz _ (List.mem_append.mpr (.inl hp))
    · intro p hp
      rw [same p (List.mem_append.mpr (.inr hp))]
      exact hn p hp
  · rintro ⟨x, hx, hz, hn⟩
    refine ⟨x, ?_, hn⟩
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hz p h
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact hx i

private def addZero (c : Clause ℕ K) (p : PolyExpr ℕ K) : Clause ℕ K :=
  ⟨p :: c.zeros, c.nonzeros⟩

private def addNonzero (c : Clause ℕ K) (p : PolyExpr ℕ K) : Clause ℕ K :=
  ⟨c.zeros, p :: c.nonzeros⟩

private def commit (G : ℕ → PolyExpr ℕ K) (c : Clause ℕ K) (p : PolyExpr ℕ K) :
    Clause ℕ K :=
  if possible G (addZero c p) then addZero c p else addNonzero c p

private theorem commit_spec (G : ℕ → PolyExpr ℕ K) (c : Clause ℕ K) (p : PolyExpr ℕ K)
    (x : ℕ → L) (h : HoldsOver (commit G c p) x) :
    HoldsOver c x ∧ (possible G (addZero c p) = true ↔ aeval x p.toMv = 0) := by
  unfold commit at h
  split at h
  · rename_i yes
    exact ⟨⟨fun q hq => h.1 q (List.mem_cons_of_mem _ hq), h.2⟩,
      fun _ => h.1 p (List.mem_cons_self), fun _ => yes⟩
  · rename_i no
    exact ⟨⟨h.1, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩,
      fun he => (no he).elim, fun he => (h.2 p (List.mem_cons_self) he).elim⟩

variable [Encodable (PolyExpr ℕ K)]

private def query (n : ℕ) : PolyExpr ℕ K :=
  (Encodable.decode (α := PolyExpr ℕ K) n).getD (.const 0)

private def stage (G : ℕ → PolyExpr ℕ K) : ℕ → Clause ℕ K
  | 0 => ⟨[], []⟩
  | n + 1 => commit G (stage G n) (query n)

/-- Favor equality exactly when all decisions before the code of this
expression are compatible with imposing equality. -/
def checkZero (G : ℕ → PolyExpr ℕ K) (p : PolyExpr ℕ K) : Bool :=
  possible G (addZero (stage G (Encodable.encode p)) p)

private theorem earlier (G : ℕ → PolyExpr ℕ K) (x : ℕ → L) {m n : ℕ} (hmn : m ≤ n) :
    HoldsOver (stage G n) x → HoldsOver (stage G m) x := by
  induction n, hmn using Nat.le_induction with
  | base => exact id
  | succ n _ ih =>
    rw [stage]
    exact fun h => ih (commit_spec G (stage G n) (query n) x h).1

private theorem realizable (G : ℕ → PolyExpr ℕ K)
    (extend : ∀ (n : ℕ) (x : ℕ → L), (∀ i < n, aeval x (G i).toMv = 0) →
      ∃ y : ℕ → L, Valid G y ∧ ∀ i < n, y i = x i)
    (n : ℕ) : ∃ x : ℕ → L, Valid G x ∧ HoldsOver (stage G n) x := by
  induction n with
  | zero =>
    obtain ⟨x, hx, _⟩ := extend 0 (fun _ => 0) (fun i hi => (Nat.not_lt_zero i hi).elim)
    exact ⟨x, hx, by simp [stage, HoldsOver]⟩
  | succ n ih =>
    rw [stage, commit]
    split
    · rename_i yes
      exact (possible_iff G extend _).mp yes
    · rename_i no
      obtain ⟨x, hx, hz, hn⟩ := ih
      refine ⟨x, hx, hz, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · intro he
        apply no
        apply (possible_iff G extend _).mpr
        refine ⟨x, hx, ?_, hn⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | h
        · exact he
        · exact hz q h
      · exact hn p h

theorem consistent (G : ℕ → PolyExpr ℕ K)
    (extend : ∀ (n : ℕ) (x : ℕ → L), (∀ i < n, aeval x (G i).toMv = 0) →
      ∃ y : ℕ → L, Valid G y ∧ ∀ i < n, y i = x i) :
    ∃ x : ℕ → ℕ → L, (∀ n, Valid G (x n)) ∧
      ∀ p : PolyExpr ℕ K, ∀ᶠ n in atTop, (checkZero G p = true ↔ aeval (x n) p.toMv = 0) := by
  choose x hx using realizable G extend
  refine ⟨x, fun n => (hx n).1, ?_⟩
  intro p
  refine eventually_atTop.2 ⟨Encodable.encode p + 1, ?_⟩
  intro n hn
  have h := earlier G (x n) hn (hx n).2
  rw [stage, query, Encodable.encodek] at h
  exact (commit_spec G (stage G (Encodable.encode p)) p (x n) h).2

end Q476.Algo.Closure
