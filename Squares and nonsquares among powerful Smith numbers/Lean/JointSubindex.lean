import Mathlib

namespace Smith

private theorem shiftSum (q c x : ℕ) (hq : 0 < q) (hc : q.Coprime c)
    (g : ℕ → ℂ) :
    (∑ i ∈ Finset.range q, g ((x+c*i)%q)) = ∑ i ∈ Finset.range q, g i := by
  let f : Fin q → Fin q := fun i => ⟨(x+c*i.val)%q, Nat.mod_lt _ hq⟩
  have hf : Function.Injective f := by
    intro i j he
    have he' : x+c*i.val ≡ x+c*j.val [MOD q] := congrArg Fin.val he
    have h : i.val ≡ j.val [MOD q] := Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel (Nat.ModEq.refl x) he')
    change i.val%q = j.val%q at h
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h
    exact Fin.ext h
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  exact Equiv.sum_comp (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)) (fun i => g i.val)

private theorem splitSum399 (a b : ℕ) (g : ℕ → ℂ) :
    (∑ i ∈ Finset.range (a*b), g i) = ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, g (i*b+j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem subindexAux (d q c x : ℕ) (hd : 0 < d) (hq : 0 < q)
    (hc : q.Coprime c) (g : ℕ → ℂ) :
    (∑ m ∈ Finset.range (q*d), g ((x+c*d*m)%(q*d))) =
      ∑ t ∈ Finset.range (q*d), if t % d = x % d then (d : ℂ) * g t else 0 := by
  have key (m : ℕ) : (x+c*d*m)%(q*d) = (x/d+c*m)%q*d+x%d := by
    have h : x+c*d*m = (x/d+c*m)/q * (q*d) + ((x/d+c*m)%q*d+x%d) := by
      calc
        _ = (x/d+c*m)*d+x%d := by
          have := Nat.div_add_mod x d
          linear_combination -this
        _ = _ := by
          conv_lhs => rw [← Nat.div_add_mod (x/d+c*m) q]
          ring
    have hl : (x/d+c*m)%q*d+x%d < q*d := by
      have h₁ := Nat.mul_le_mul_right d (Nat.mod_lt (x/d+c*m) hq)
      rw [Nat.succ_mul] at h₁
      exact lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt x hd) _) h₁
    rw [h, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  conv_lhs => rw [Nat.mul_comm q d, splitSum399]
  conv_rhs => rw [splitSum399]
  calc
    _ = ∑ _j ∈ Finset.range d, ∑ i ∈ Finset.range q, g (i*d+x%d) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← shiftSum q c (x/d+c*(j*q)) hq hc (fun i => g (i*d+x%d))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Nat.mul_comm d q, key, Nat.mul_add c, Nat.add_assoc]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single_of_mem (x%d) (Finset.mem_range.mpr (Nat.mod_lt _ hd))]
      · simp [Nat.add_comm (i*d)]
      · intro j hj hne
        rw [Nat.add_comm (i*d), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hj), if_neg hne]

theorem subindex (Q : ℕ) (hQ : 0 < Q) (C x : ℕ) (g : ℕ → ℂ) :
    (∑ m ∈ Finset.range Q, g ((x+C*m)%Q)) =
    ∑ t ∈ Finset.range Q, if t % (Nat.gcd C Q) = x % (Nat.gcd C Q) then (Nat.gcd C Q : ℂ) * g t else 0 := by
  have hd := Nat.gcd_pos_of_pos_right C hQ
  have hq := Nat.div_pos (Nat.le_of_dvd hQ (Nat.gcd_dvd_right C Q)) hd
  have hs := subindexAux _ _ _ x hd hq (Nat.coprime_div_gcd_div_gcd hd).symm g
  rwa [Nat.div_mul_cancel (Nat.gcd_dvd_right C Q), Nat.div_mul_cancel (Nat.gcd_dvd_left C Q)] at hs

end Smith
