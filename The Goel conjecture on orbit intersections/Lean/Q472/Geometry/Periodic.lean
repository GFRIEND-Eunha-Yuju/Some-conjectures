import Mathlib

/-!
Section 5. The finite state space here is the quotient by the multiple
annihilating torsion. Its construction and the induced transition map are
inputs. For a finite type with decidable equality, `firstRepeat` searches
the first `card S + 1` iterates. Any valid repetition gives a finite family
of branches with a constant quotient value on each branch.
-/

namespace Q472.Geometry.Periodic

variable {S : Type*}

/-- Before the cycle, step zero encodes a single index. -/
def step (i j r : ℕ) : ℕ := if r < i then 0 else j - i

theorem step_pos {i j r : ℕ} (hij : i < j) (hir : i ≤ r) :
    0 < step i j r := by
  rw [step, ite_eq_right (not_lt_of_ge hir)]
  exact Nat.sub_pos_of_lt hij

theorem cover {i j : ℕ} (hij : i < j) (n : ℕ) :
    ∃ r : Fin j, ∃ k : ℕ, n = r.val + step i j r.val * k := by
  by_cases hn : n < i
  · exact ⟨⟨n, lt_trans hn hij⟩, 0, by simp⟩
  · have hrem := Nat.mod_lt (n - i) (Nat.sub_pos_of_lt hij)
    refine ⟨⟨i + (n - i) % (j - i), by omega⟩, (n - i) / (j - i), ?_⟩
    change n = i + (n - i) % (j - i) +
      step i j (i + (n - i) % (j - i)) * ((n - i) / (j - i))
    have htail : ¬ i + (n - i) % (j - i) < i := by omega
    rw [step, ite_eq_right htail, Nat.add_assoc, Nat.mod_add_div]
    omega

theorem periodic_from {f : S → S} {x : S} {i j : ℕ}
    (hij : i < j) (h : f^[i] x = f^[j] x) (t : ℕ) (ht : i ≤ t) :
    f^[t + (j - i)] x = f^[t] x := by
  calc
    f^[t + (j - i)] x = f^[(t - i) + j] x := by
      rw [show t + (j - i) = (t - i) + j by omega]
    _ = f^[(t - i) + i] x := by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, h]
    _ = f^[t] x := by rw [Nat.sub_add_cancel ht]

theorem constant_on_branch {f : S → S} {x : S} {i j : ℕ}
    (hij : i < j) (h : f^[i] x = f^[j] x) (r : Fin j) (k : ℕ) :
    f^[r.val + step i j r.val * k] x = f^[r.val] x := by
  by_cases hr : r.val < i
  · simp [step, hr]
  · rw [step, ite_eq_right hr]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (periodic_from hij h (r.val + (j - i) * k) (by omega)).trans ih

theorem exists_repeat [Fintype S] (f : S → S) (x : S) :
    ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card S ∧ f^[i] x = f^[j] x := by
  have h : ¬ Function.Injective
      (fun n : Fin (Fintype.card S + 1) => f^[n.val] x) := by
    intro hinj
    have hcard := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at hcard
    omega
  by_contra hnone
  apply h
  intro a b hab
  by_contra hne
  apply hnone
  have hval : a.val ≠ b.val := fun he => hne (Fin.ext he)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · exact ⟨a.val, b.val, hlt, Nat.le_of_lt_succ b.isLt, hab⟩
  · exact ⟨b.val, a.val, hgt, Nat.le_of_lt_succ a.isLt, hab.symm⟩

theorem exists_branches [Fintype S] (f : S → S) (x : S) :
    ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card S ∧
      (∀ n : ℕ, ∃ r : Fin j, ∃ k : ℕ, n = r.val + step i j r.val * k) ∧
      (∀ r : Fin j, ∀ k : ℕ, f^[r.val + step i j r.val * k] x = f^[r.val] x) := by
  obtain ⟨i, j, hij, hj, h⟩ := exists_repeat f x
  exact ⟨i, j, hij, hj, cover hij, constant_on_branch hij h⟩

section Search

variable [DecidableEq S]

def priorHits (f : S → S) (x : S) (j : ℕ) : Finset ℕ :=
  (Finset.range j).filter fun i => f^[i] x = f^[j] x

variable [Fintype S]

def repeatEnds (f : S → S) (x : S) : Finset ℕ :=
  (Finset.range (Fintype.card S + 1)).filter fun j => (priorHits f x j).Nonempty

theorem repeatEnds_nonempty (f : S → S) (x : S) : (repeatEnds f x).Nonempty := by
  obtain ⟨i, j, hij, hj, h⟩ := exists_repeat f x
  unfold repeatEnds priorHits
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hij, h⟩⟩⟩⟩

/-- The least repeated time and the earlier time with equal state,
returned in chronological order. -/
def firstRepeat (f : S → S) (x : S) :
    {p : ℕ × ℕ // p.1 < p.2 ∧ p.2 ≤ Fintype.card S ∧ f^[p.1] x = f^[p.2] x} := by
  let j := (repeatEnds f x).min' (repeatEnds_nonempty f x)
  have hj : j ∈ repeatEnds f x :=
    Finset.min'_mem (repeatEnds f x) (repeatEnds_nonempty f x)
  unfold repeatEnds at hj
  have hits : (priorHits f x j).Nonempty := (Finset.mem_filter.mp hj).2
  let i := (priorHits f x j).min' hits
  have hi : i ∈ priorHits f x j := Finset.min'_mem (priorHits f x j) hits
  unfold priorHits at hi
  refine ⟨(i, j), ?_, ?_, ?_⟩
  · exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  · exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  · exact (Finset.mem_filter.mp hi).2

end Search

end Q472.Geometry.Periodic
