import Base

namespace Israel

theorem shiftBound (x : ℕ) : x < 10^x := by
  induction x with
  | zero => norm_num
  | succ x ih => rw [pow_succ]; omega

theorem F_step (x a : ℕ) (ha : a < 10) : F (10*x+a)=F x+F a := by
  rw [mul_comm 10]
  exact F_append x a 1 (by simpa using ha)

def defects (n : ℕ)
    (inv : ∀ y, ∃ z, F (n*z) - F z = -(F (n*y) - F y)) : AddSubgroup (ℕ → ℤ) where
  carrier := {v | ∃ z, F (n*z) - F z = v}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    let k := n*y+y
    have h := shiftBound k
    refine ⟨x * 10^k + y, ?_⟩
    rw [mul_add n, ← mul_assoc, F_append _ _ k (by omega), F_append x y k (by omega)]
    abel
  neg_mem' := by
    rintro _ ⟨x,rfl⟩
    exact inv x

theorem quotient_step (n : ℕ) (hn : 1 < n)
    (inv : ∀ y, ∃ z, F (n*z) - F z = -(F (n*y) - F y))
    (y j : ℕ) (hj : j < n) :
    (QuotientAddGroup.mk' (defects n inv)) (F (n*y+j)) =
    (QuotientAddGroup.mk' (defects n inv)) (F y) +
    (QuotientAddGroup.mk' (defects n inv)) (F j) := by
  let π := QuotientAddGroup.mk' (defects n inv)
  have vanish (x : ℕ) : π (F (n*x)) = π (F x) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩
  let r := n - j * 10^n % n
  let u := j * 10^n / n + 1
  have hu : n*u = j * 10^n + r := by
    have h := Nat.mod_add_div (j * 10^n) n
    have hm := Nat.mod_lt (j * 10^n) (by omega : 0<n)
    unfold u r
    rw [mul_add, mul_one]
    omega
  have hr : r < 10^n := lt_of_le_of_lt (Nat.sub_le _ _) (shiftBound n)
  have hl : u < 10^n := by
    apply Nat.lt_of_mul_lt_mul_left (a:=n)
    have ht := Nat.mul_le_mul_right (10^n) (show j+1 ≤ n from hj)
    rw [Nat.succ_mul] at ht
    omega
  have eq := vanish (y * 10^n + u)
  rw [show n * (y * 10^n + u) = (n*y+j)*10^n+r by rw [mul_add,hu];ring,
    F_append _ r n hr,F_append y u n hl,map_add,map_add] at eq
  have eq' := vanish u
  rw [hu,F_append j r n hr,map_add] at eq'
  rw [← eq',← add_assoc] at eq
  exact add_right_cancel eq

end Israel

