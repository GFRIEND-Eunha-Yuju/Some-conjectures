import Digits

namespace Smith

private theorem jump_part {k c n : ℕ} (hc : 0 < c) (hb : c < 10^k)
    (hn : (c*n+1) % 10^(k+1) = 10^k) :
    S (c*(n+1)) + S (10^k-1) = S (c*n) + S 1 + S (c-1) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, c*n+1 = a*10^(k+1)+10^k := by
    refine ⟨(c*n+1) / 10^(k+1), ?_⟩
    have h := Nat.mod_add_div (c*n+1) (10^(k+1))
    rw [hn, Nat.add_comm, Nat.mul_comm (10^(k+1))] at h
    exact h.symm
  have he : c*n = a*10^(k+1) + (10^k-1) := by omega
  have hf : c*(n+1) = a*10^(k+1) + (1*10^k+(c-1)) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have hu : 10^k - 1 < 10^(k+1) := by rw [pow_succ]; omega
  have hv : 1*10^k+(c-1) < 10^(k+1) := by rw [pow_succ]; omega
  have hw : c-1 < 10^k := by omega
  rw [hf, he, S_append hv, S_append hu, S_append hw]
  omega

theorem jump {k c n m : ℕ} (hc : 0 < c) (hb : c < 10^k)
    (hn : (c*n+1) % 10^(k+1) = 10^k)
    (hm : (c*m+1) % 10^(k+2) = 10^(k+1)) :
    S (c*(n+1)) + S (c*m) = S (c*n) + S (c*(m+1)) + 9 := by
  have h := jump_part hc hb hn
  have h' := jump_part (k := k+1) hc (by rw [pow_succ]; omega) hm
  have he : 10^(k+1) - 1 = 9*10^k + (10^k - 1) := by rw [pow_succ]; omega
  have hs : S 9 = 9 := by decide
  rw [he, S_append (by omega : 10^k-1 < 10^k), hs] at h'
  omega

end Smith
