import Mathlib

/-! Finite splits of the two orbit indices in §§3 and 5.
The input period for coverage is positive. The auxiliary zero stride
represents a fixed index, including after a further subdivision.
For quotient pruning, eventual periodicity is an input to the last lemmas.
-/

namespace Q472.Decision.Residue

/-- A branch stores its initial index and stride. -/
def index (p : ℕ × ℕ) (k : ℕ) : ℕ := p.1 + p.2 * k

@[simp] theorem index_singleton (n k : ℕ) : index (n, 0) k = n := by
  simp [index]

/-- Keep the map back to the original indices after a second split. -/
def compose (outer inner : ℕ × ℕ) : ℕ × ℕ :=
  (index outer inner.1, outer.2 * inner.2)

theorem index_compose (outer inner : ℕ × ℕ) (k : ℕ) :
    index (compose outer inner) k = index outer (index inner k) := by
  simp only [compose, index, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

def branches (cut period : ℕ) : List (ℕ × ℕ) :=
  (List.range cut).map (fun i => (i, 0)) ++
    (List.range period).map (fun r => (cut + r, period))

@[simp] theorem length_branches (cut period : ℕ) :
    (branches cut period).length = cut + period := by
  simp [branches]

/-- Compute the branch and local parameter corresponding to an original index. -/
def locate (cut period n : ℕ) : (ℕ × ℕ) × ℕ :=
  if n < cut then ((n, 0), 0)
  else ((cut + (n - cut) % period, period), (n - cut) / period)

theorem locate_spec {cut period : ℕ} (h : 0 < period) (n : ℕ) :
    (locate cut period n).1 ∈ branches cut period ∧
    index (locate cut period n).1 (locate cut period n).2 = n := by
  unfold branches
  by_cases hn : n < cut
  · rw [locate, ite_eq_left hn]
    exact ⟨List.mem_append.mpr (.inl (List.mem_map.mpr
      ⟨n, List.mem_range.mpr hn, rfl⟩)), index_singleton n 0⟩
  · rw [locate, ite_eq_right hn]
    constructor
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr
        ⟨(n - cut) % period, List.mem_range.mpr (Nat.mod_lt _ h), rfl⟩))
    · change cut + (n - cut) % period + period * ((n - cut) / period) = n
      rw [Nat.add_assoc, Nat.mod_add_div, Nat.add_sub_of_le (Nat.le_of_not_lt hn)]

theorem cover {cut period : ℕ} (h : 0 < period) (n : ℕ) :
    ∃ p ∈ branches cut period, ∃ k, index p k = n := by
  obtain ⟨hp, hk⟩ := locate_spec (cut := cut) h n
  exact ⟨_, hp, _, hk⟩

/-- No matching constraint is placed on the two cuts or periods. -/
theorem split_iff (P : ℕ → ℕ → Prop) {a b d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    (∃ n m, P n m) ↔
      ∃ p ∈ branches a d, ∃ q ∈ branches b e, ∃ i j, P (index p i) (index q j) := by
  constructor
  · rintro ⟨n, m, hnm⟩
    obtain ⟨p, hp, i, hi⟩ := cover (cut := a) hd n
    obtain ⟨q, hq, j, hj⟩ := cover (cut := b) he m
    exact ⟨p, hp, q, hq, i, j, by rw [hi, hj]; exact hnm⟩
  · rintro ⟨p, _, q, _, i, j, hij⟩
    exact ⟨index p i, index q j, hij⟩

theorem constant_on_branch {α : Type*} {f : ℕ → α} {cut period : ℕ}
    (hf : ∀ n, cut ≤ n → f (n + period) = f n)
    {p : ℕ × ℕ} (hp : p ∈ branches cut period) (k : ℕ) :
    f (index p k) = f p.1 := by
  unfold branches at hp
  rcases List.mem_append.mp hp with h | h
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    rw [index_singleton]
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
    change f (cut + r + period * k) = f (cut + r)
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hf (cut + r + period * k) (by omega), ih]

/-- Compare quotient values just once per branch pair. The remaining predicate
may depend on the original indices, for example through free coordinates. -/
theorem prune_iff {α : Type*} {f g : ℕ → α} (P : ℕ → ℕ → Prop)
    {a b d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hf : ∀ n, a ≤ n → f (n + d) = f n)
    (hg : ∀ m, b ≤ m → g (m + e) = g m) :
    (∃ n m, f n = g m ∧ P n m) ↔
      ∃ p ∈ branches a d, ∃ q ∈ branches b e,
        f p.1 = g q.1 ∧ ∃ i j, P (index p i) (index q j) := by
  rw [split_iff (fun n m => f n = g m ∧ P n m) (a := a) (b := b) hd he]
  constructor
  · rintro ⟨p, hp, q, hq, i, j, hfg, hij⟩
    rw [constant_on_branch hf hp i, constant_on_branch hg hq j] at hfg
    exact ⟨p, hp, q, hq, hfg, i, j, hij⟩
  · rintro ⟨p, hp, q, hq, hfg, i, j, hij⟩
    refine ⟨p, hp, q, hq, i, j, ?_, hij⟩
    rw [constant_on_branch hf hp i, constant_on_branch hg hq j, hfg]

end Q472.Decision.Residue
