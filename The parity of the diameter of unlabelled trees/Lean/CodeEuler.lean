import Mathlib
namespace Walsh.Code
open Finset
variable {α : Type}

private theorem mass (w : α → ℕ) (a : α) (s : Multiset α) [DecidableEq α] :
    w a * s.count a ≤ (s.map w).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    by_cases h : a = b
    · subst b
      simp only [Multiset.count_cons_self, Multiset.map_cons, Multiset.sum_cons, Nat.mul_add, mul_one]
      omega
    · rw [Multiset.count_cons_of_ne h, Multiset.map_cons, Multiset.sum_cons]
      omega

private theorem mark [DecidableEq α] (w : α → ℕ) (A : ℕ → Finset α)
    (P : α → Prop) (pos : ∀ a, 0 < w a) (ha : ∀ n a, a ∈ A n ↔ w a = n ∧ P a)
    (n : ℕ) (s : Multiset α) (h : (s.map w).sum ≤ n) (hs : ∀ a ∈ s, P a) :
    (∑ k ∈ range n, ∑ d ∈ (k+1).divisors, ∑ a ∈ A d,
      if k+1 ≤ d * s.count a then d else 0) = (s.map w).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons] at h ⊢
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hs
    let m := w b * (s.count b + 1)
    have hp : 0 < m := Nat.mul_pos (pos _) (Nat.succ_pos _)
    have hm : m ≤ n := by
      unfold m
      rw [Nat.mul_add, mul_one]
      have := mass w b s
      omega
    have step (k d : ℕ) (hd : d ∈ (k+1).divisors) (a : α) (ha' : a ∈ A d) :
        (if k+1 ≤ d * (b ::ₘ s).count a then d else 0) =
          (if d = w b ∧ a = b ∧ k+1 = m then d else 0) +
          (if k+1 ≤ d * s.count a then d else 0) := by
      by_cases hab : a = b
      · subst a
        have he := ((ha d b).mp ha').1
        subst d
        obtain ⟨i, hi⟩ := Nat.dvd_of_mem_divisors hd
        rw [Multiset.count_cons_self, hi]
        simp only [m, Nat.mul_le_mul_left_iff (pos b), Nat.mul_right_inj (pos b).ne',
          true_and]
        split_ifs <;> omega
      · simp [hab, Multiset.count_cons_of_ne hab]
    have impulse (k : ℕ) :
        (∑ d ∈ (k+1).divisors, ∑ a ∈ A d,
          if d = w b ∧ a = b ∧ k+1 = m then d else 0) =
          if k = m - 1 then w b else 0 := by
      by_cases hh : k+1 = m
      · have hd : w b ∈ (k+1).divisors :=
          Nat.mem_divisors.mpr ⟨⟨_, hh⟩, by omega⟩
        have he : k = m - 1 := by omega
        rw [if_pos he]
        rw [sum_eq_single_of_mem (w b) hd]
        · simp [hh, (ha (w b) b).mpr ⟨rfl,hs.1⟩]
        · intro d _ hne
          simp [hne]
      · have he : k ≠ m-1 := by omega
        simp [hh,he]
    have expand (k : ℕ) :
        (∑ d ∈ (k+1).divisors, ∑ a ∈ A d,
          if k+1 ≤ d * (b ::ₘ s).count a then d else 0) =
          (if k = m-1 then w b else 0) +
          (∑ d ∈ (k+1).divisors, ∑ a ∈ A d,
            if k+1 ≤ d * s.count a then d else 0) := by
      rw [← impulse, ← sum_add_distrib]
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl (step k d hd)
    simp_rw [expand]
    rw [sum_add_distrib, ih (by omega) hs.2]
    simp [show m-1 < n by omega]

private theorem copies [DecidableEq α] (w : α → ℕ) (M : ℕ → Finset (Multiset α))
    (P : α → Prop) (pos : ∀ a, 0 < w a)
    (hm : ∀ n s, s ∈ M n ↔ (s.map w).sum = n ∧ ∀ a ∈ s, P a)
    (n k : ℕ) (hk : k < n) (a : α) (hp : P a) (hd : w a ∣ k+1) :
    ((M n).filter (fun s => k+1 ≤ w a * s.count a)).card = (M (n-1-k)).card := by
  obtain ⟨i,hi⟩ := hd
  let u := Multiset.replicate i a
  have hu : (u.map w).sum = k+1 := by simp [u, hi, mul_comm]
  have hle (s : Multiset α) : k+1 ≤ w a * s.count a ↔ u ≤ s := by
    rw [hi, Nat.mul_le_mul_left_iff (pos a), Multiset.le_count_iff_replicate_le]
  symm
  refine card_bij (fun t _ => u + t) ?_ ?_ ?_
  · intro t ht
    rw [mem_filter, hm, hle, Multiset.map_add, Multiset.sum_add, hu, ((hm _ _).mp ht).1]
    refine ⟨⟨by omega,?_⟩, le_self_add⟩
    intro x hx
    rcases Multiset.mem_add.mp hx with hx|hx
    · have he := (Multiset.mem_replicate.mp hx).2
      subst x
      exact hp
    · exact ((hm _ _).mp ht).2 _ hx
  · intro t _ y _ he
    exact add_left_cancel he
  · intro s hs
    rw [mem_filter, hm, hle] at hs
    obtain ⟨t,rfl⟩ := exists_add_of_le hs.2
    refine ⟨t,(hm _ _).mpr ?_,rfl⟩
    refine ⟨?_,fun x hx => hs.1.2 x (Multiset.mem_add.mpr (Or.inr hx))⟩
    have he := hs.1.1
    rw [Multiset.map_add, Multiset.sum_add, hu] at he
    omega

theorem eulerP (w : α → ℕ) (A : ℕ → Finset α) (M : ℕ → Finset (Multiset α))
    (P : α → Prop) (pos : ∀ a, 0 < w a) (ha : ∀ n a, a ∈ A n ↔ w a = n ∧ P a)
    (hm : ∀ n s, s ∈ M n ↔ (s.map w).sum = n ∧ ∀ a ∈ s, P a) (n : ℕ) :
    (n:ℝ) * (M n).card = ∑ k ∈ Finset.range n, ((M (n-1-k)).card:ℝ) *
      ∑ d ∈ (k+1).divisors, (d:ℝ) * (A d).card := by
  classical
  suffices hh : n * (M n).card = ∑ k ∈ range n, (M (n-1-k)).card *
      ∑ d ∈ (k+1).divisors, d * (A d).card by exact_mod_cast hh
  calc
    _ = ∑ s ∈ M n, ∑ k ∈ range n, ∑ d ∈ (k+1).divisors, ∑ a ∈ A d,
          if k+1 ≤ d * s.count a then d else 0 := by
      rw [show n * (M n).card = ∑ _s ∈ M n, n by simp [mul_comm]]
      refine sum_congr rfl fun s hs => ?_
      have he := (hm _ _).mp hs
      rw [mark w A P pos ha n s he.1.le he.2, he.1]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun d hd => ?_
      rw [sum_comm, show d * (A d).card = ∑ _a ∈ A d, d by simp [mul_comm], mul_sum]
      refine sum_congr rfl fun a h => ?_
      obtain ⟨he,hp⟩ := (ha _ _).mp h
      subst d
      rw [← sum_filter, sum_const, smul_eq_mul,
        copies w M P pos hm n k (mem_range.mp hk) a hp (Nat.dvd_of_mem_divisors hd)]
theorem euler (w : α → ℕ) (A : ℕ → Finset α) (M : ℕ → Finset (Multiset α))
    (pos : ∀ a, 0 < w a) (ha : ∀ n a, a ∈ A n ↔ w a = n)
    (hm : ∀ n s, s ∈ M n ↔ (s.map w).sum = n) (n : ℕ) :
    (n:ℝ) * (M n).card = ∑ k ∈ Finset.range n, ((M (n-1-k)).card:ℝ) *
      ∑ d ∈ (k+1).divisors, (d:ℝ) * (A d).card := by
  exact eulerP w A M (fun _ => True) pos (by simpa using ha) (by simpa using hm) n
end Walsh.Code

