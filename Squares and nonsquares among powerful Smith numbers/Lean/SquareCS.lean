import Digits

namespace Smith
open Finset

private theorem block_sum (H W : ℕ) (g : ℕ → ℕ) :
    ∑ m ∈ range (H * W), g m = ∑ a ∈ range H, ∑ b ∈ range W, g (a + H * b) := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ (n := W)]
    rw [sum_add_distrib]
    simp [add_comm]

theorem collision_count (H W C : ℕ) (B : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ b < W, ∀ d < W, b ≠ d →
      ((range H).filter (fun a => f (a+H*b) = f (a+H*d))).card * W ≤ C * H) :
    ((range (H*W)).filter (fun m => f m ∈ B)).card ^ 2 ≤
      B.card * H * ((C+1) * H * W) := by
  by_cases hw : W = 0
  · simp [hw]
  let I (a b y : ℕ) : ℕ := if f (a + H*b) = y then 1 else 0
  let F (x : ℕ × ℕ) := ∑ b ∈ range W, I x.1 b x.2
  let P (b d : ℕ) := ((range H).filter (fun a => f (a+H*b) = f (a+H*d))).card
  have hs : ((range (H*W)).filter (fun m => f m ∈ B)).card =
      ∑ x ∈ range H ×ˢ B, F x := by
    rw [card_filter, block_sum, sum_product]
    apply sum_congr rfl
    intro a _
    unfold F
    rw [sum_comm (s := B)]
    simp [I]
  have hp : ∀ b ∈ range W, (∑ d ∈ range W, P b d) ≤ (C+1)*H := by
    intro b hb
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hw)
    rw [sum_mul]
    calc
      _ ≤ ∑ d ∈ range W, (C*H + if b = d then H*W else 0) := by
        apply sum_le_sum
        intro d hd
        by_cases hbd : b = d
        · subst d
          simp [P]
        · simpa [hbd, P] using h b (mem_range.mp hb) d (mem_range.mp hd) hbd
      _ = _ := by
        rw [sum_add_distrib]
        simp [hb]
        ring
  have hp' (b d : ℕ) : (∑ x ∈ range H ×ˢ B, I x.1 b x.2 * I x.1 d x.2) ≤ P b d := by
    unfold P
    rw [sum_product, card_filter]
    apply sum_le_sum
    intro a _
    simp only [I, ite_mul, one_mul, zero_mul, sum_ite_eq]
    by_cases hbd : f (a+H*b) = f (a+H*d)
    · simp [hbd]; split <;> omega
    · simp [hbd, Ne.symm hbd]
  have he : (∑ x ∈ range H ×ˢ B, F x ^ 2) ≤ (C+1)*H*W := by
    simp only [F, sq, sum_mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _b ∈ range W, (C+1)*H := by
        apply sum_le_sum
        intro b hb
        rw [sum_comm]
        exact le_trans (sum_le_sum fun d _ => hp' b d) (hp b hb)
      _ = _ := by simp [mul_comm]
  rw [hs]
  have ht := sum_mul_sq_le_sq_mul_sq (range H ×ˢ B) (fun _ => (1 : ℕ)) F
  simp only [one_mul, one_pow, sum_const, card_product, card_range, smul_eq_mul, mul_one] at ht
  rw [Nat.mul_comm B.card H]
  exact ht.trans (Nat.mul_le_mul_left _ he)

end Smith
