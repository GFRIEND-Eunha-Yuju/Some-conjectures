import Mathlib

namespace Israel

-- Both sums use a single reindexing by quotient and remainder.
private theorem balance_aux {G : Type} [AddCommGroup G] (n : ℕ)
    (F : ℕ → ℕ → G) :
    (∑ e : Fin (10*n), F (e.val % 10) (e.val / 10)) =
    (∑ e : Fin (10*n), F (e.val / n) (e.val % n)) := by
  let perm : Fin (10*n) → Fin (10*n) := fun e =>
    ⟨e.val / 10 + n * (e.val % 10), by
      have he := e.isLt
      have h : e.val / 10 < n := by omega
      calc
        _ < n + n * (e.val % 10) := Nat.add_lt_add_right h _
        _ = n * (e.val % 10 + 1) := by ring
        _ ≤ n * 10 := Nat.mul_le_mul_left n (by omega)
        _ = _ := Nat.mul_comm _ _⟩
  have hp (e : Fin (10*n)) : (perm e).val / n = e.val % 10 ∧
      (perm e).val % n = e.val / 10 := by
    have he := e.isLt
    have h : e.val / 10 < n := by omega
    change (e.val / 10 + n * (e.val % 10)) / n = _ ∧
      (e.val / 10 + n * (e.val % 10)) % n = _
    rw [Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt h,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, zero_add]
    exact ⟨rfl,rfl⟩
  have inj : Function.Injective perm := by
    intro a b hab
    have ha := hp a
    have hb := hp b
    rw [hab] at ha
    apply Fin.ext
    omega
  let p := Equiv.ofBijective perm (Finite.injective_iff_bijective.mp inj)
  apply Fintype.sum_equiv p
  intro e
  change _ = F ((perm e).val / n) ((perm e).val % n)
  rw [(hp e).1, (hp e).2]

theorem labels_sum {G : Type} [AddCommGroup G] (n : ℕ) (F : ℕ → G) :
    (∑ e : Fin (10*n), (F (e.val % 10) - F (e.val / n))) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact balance_aux n (fun x _ => F x)

theorem flow_sum {G : Type} [AddCommGroup G] (n : ℕ) (F : ℕ → G) :
    (∑ e : Fin (10*n), (F (e.val / 10) - F (e.val % n))) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact balance_aux n (fun _ y => F y)

end Israel

