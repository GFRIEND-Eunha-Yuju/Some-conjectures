import Mathlib

namespace Israel

def len (x : ℕ) := (Nat.digits 10 x).length

def F (x : ℕ) : ℕ → ℤ := fun i => if i = 0 then 0 else ((Nat.digits 10 x).count i : ℤ)

def Solution (n m : ℕ) : Prop := 0 < m ∧ ¬10 ∣ m ∧ ∃ X k : ℕ, 10^k ≤ X ∧ ¬10 ∣ X ∧ n*X = m*10^k ∧ (Nat.digits 10 X).Perm (Nat.digits 10 m ++ Nat.digits 10 n)

def Good (n : ℕ) : Prop := n%3 ≠ 1 ∧ ∃ p:ℕ, (p=2 ∨ p=5) ∧ p^(2*len n-1) ∣ n

theorem F_zero : F 0 = 0 := by
  funext i
  simp [F]

private theorem nonzero_length (l : List ℕ) :
    (l.filter (fun a => a != 0)).length + l.count 0 = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a = 0
    · subst a; simp [List.count_cons]; omega
    · simp [List.count_cons, h, Ne.symm h]; omega

theorem perm_of_F (X m n : ℕ) (hl : len X = len m + len n) (hf : F X = F m + F n) :
    (Nat.digits 10 X).Perm (Nat.digits 10 m ++ Nat.digits 10 n) := by
  let l := Nat.digits 10 X
  let r := Nat.digits 10 m ++ Nat.digits 10 n
  have h : ∀ i, i ≠ 0 → l.count i = r.count i := by
    intro i hi
    have ht := congrFun hf i
    simp [F, hi] at ht
    simp [l,r]
    omega
  have hp : (l.filter (fun a => a != 0)).Perm (r.filter (fun a => a != 0)) := by
    apply List.perm_iff_count.mpr
    intro i
    by_cases hi : i = 0
    · subst i; rw [List.count_eq_zero_of_not_mem (by simp : 0 ∉ l.filter (fun a => a != 0)), List.count_eq_zero_of_not_mem (by simp : 0 ∉ r.filter (fun a => a != 0))]
    · simp [List.count_filter, hi, h i hi]
  change l.Perm r
  apply List.perm_iff_count.mpr
  intro i
  by_cases hi : i = 0
  · subst i
    have he : l.length = r.length := by simpa [l,r,len] using hl
    have := hp.length_eq
    have := nonzero_length l
    have := nonzero_length r
    omega
  · exact h i hi

private theorem F_cons (a y : ℕ) (ha : a < 10) :
    F (a + 10*y) = F y + fun i => if i = 0 then 0 else if a = i then 1 else 0 := by
  by_cases h : a ≠ 0 ∨ y ≠ 0
  · funext i
    simp only [F, Nat.digits_add 10 (by decide) a y ha h, Pi.add_apply, List.count_cons]
    by_cases hi : i = 0
    · simp [hi]
    · by_cases hai : a = i
      · simp [hi, hai]
      · simp [hi, hai]
  · push Not at h
    rcases h with ⟨rfl,rfl⟩
    funext i
    by_cases hi : i = 0 <;> simp [hi, F_zero, eq_comm]

theorem F_append (x y k : ℕ) (hy : y < 10^k) : F (x*10^k+y) = F x+F y := by
  induction k generalizing y with
  | zero => simp at hy; simp [hy, F_zero]
  | succ k ih =>
    rw [pow_succ] at hy
    have h := ih (y/10) ((Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr hy)
    have hm : y % 10 < 10 := Nat.mod_lt _ (by decide)
    have ht := F_cons (y % 10) (y/10) hm
    rw [Nat.mod_add_div] at ht
    rw [show x * 10^(k+1) + y = y % 10 + 10 * (x * 10^k + y/10) by rw [pow_succ, ← mul_assoc]; omega,
      F_cons _ _ hm, h, add_assoc]
    rw [← ht]

theorem len_append (x y k : ℕ) (hx : 0 < x) (hy : y < 10^k) :
    len (x*10^k+y) = len x+k := by
  induction k generalizing y with
  | zero => simp at hy; simp [hy]
  | succ k ih =>
    rw [pow_succ] at hy
    have h := ih (y/10) ((Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr hy)
    rw [show x * 10^(k+1) + y = y % 10 + 10 * (x * 10^k + y/10) by rw [pow_succ, ← mul_assoc]; omega]
    unfold len at *
    rw [Nat.digits_add 10 (by decide) _ _ (Nat.mod_lt _ (by decide)) (Or.inr (by positivity)), List.length_cons, h, add_assoc]

end Israel


