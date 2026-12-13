import PairCount

namespace Smith

private theorem window_close {x y D W : ℕ} (hD : 0 < D) (hW : 0 < W)
    (h : x / D % W = y / D % W) :
    x % (D*W) < y % (D*W) + D ∧ y % (D*W) < x % (D*W) + D := by
  have dec (n : ℕ) : n % (D*W) = n % D + D*(n/D%W) := by
    have hl := Nat.mod_lt n hD
    have hu := Nat.mul_le_mul_left D (show n/D%W + 1 ≤ W from Nat.mod_lt _ hW)
    rw [mul_add, mul_one] at hu
    have e : n = n % D + D*(n/D%W) + D*W*(n/D/W) := by
      calc
        _ = n % D + D*(n/D) := (Nat.mod_add_div n D).symm
        _ = n % D + D*(n/D%W + W*(n/D/W)) := by rw [Nat.mod_add_div (n/D) W]
        _ = _ := by ring
    nth_rw 1 [e]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [dec x, dec y, h]
  have := Nat.mod_lt x hD
  have := Nat.mod_lt y hD
  omega

private theorem small_shift {x y H W p z : ℕ} (hH : 0 < H) (hW : 0 < W)
    (e : x = y + H*p + H*W*W*z)
    (h : x / (H*W) % W = y / (H*W) % W) :
    p % (W^2) < W ∨ W^2 ≤ p % (W^2) + W := by
  have hc := window_close (Nat.mul_pos hH hW) hW h
  have eq : x % (H*W*W) = (y % (H*W*W) + H*(p%(W^2))) % (H*W*W) := by
    rw [e, Nat.add_mul_mod_self_left]
    have eq' : y + H*p = y + H*(p%W^2) + H*W*W*(p/W^2) := by
      calc
        _ = y + H*(p%W^2 + W^2*(p/W^2)) := by rw [Nat.mod_add_div p (W^2)]
        _ = _ := by ring
    rw [eq', Nat.add_mul_mod_self_left, Nat.mod_add_mod]
  by_contra! hn
  have lo := Nat.mul_le_mul_left H hn.1
  have hi := Nat.mul_le_mul_left H hn.2.le
  rw [mul_add, pow_two W, ← mul_assoc H W W] at hi
  rw [← pow_two W] at hi
  have hy := Nat.mod_lt y (show 0 < H*W*W by positivity)
  by_cases hl : y % (H*W*W) + H*(p%(W^2)) < H*W*W
  · rw [Nat.mod_eq_of_lt hl] at eq
    omega
  · have st : H*W*W ≤ y % (H*W*W) + H*(p%(W^2)) := by omega
    have st2 : y % (H*W*W) + H*(p%(W^2)) - H*W*W < H*W*W := by omega
    rw [Nat.mod_eq_sub_mod st, Nat.mod_eq_of_lt st2] at eq
    omega

private theorem square_shift {W R c v a b d : ℕ} (hw : 0 < W) (hr : 0 < R)
    (h : c * (v * (a + R*W^2*(d+b)))^2 / (R*W^2*W) % W =
      c * (v * (a + R*W^2*d))^2 / (R*W^2*W) % W) :
    (v^2*(2*c*b)*a) % (W^2) < W ∨ W^2 ≤ (v^2*(2*c*b)*a) % (W^2) + W := by
  exact small_shift (by positivity) hw (z := c*v^2*R*(2*d*b+b^2)) (by ring) h


private theorem pair_subset (c k b d : ℕ) (hc : 0<c) (hb : b < 10^(4*k))
    (hd : d < 10^(4*k)) (hne : b ≠ d) :
    ∃ t : ℕ, 0 < t ∧ t ≤ 2*c*10^(4*k) ∧
    ((Finset.range (10^(9996*k))).filter (fun a =>
      c * (101^k * (a+10^(9996*k)*b))^2 / 10^(10000*k) % 10^(4*k) =
      c * (101^k * (a+10^(9996*k)*d))^2 / 10^(10000*k) % 10^(4*k))) ⊆
    ((Finset.range (10^(9996*k))).filter (fun a =>
      ((101^k)^2*t*a) % ((10^(4*k))^2) < 10^(4*k) ∨
      (10^(4*k))^2 ≤ ((101^k)^2*t*a) % ((10^(4*k))^2) + 10^(4*k))) := by
  have hH : (10:ℕ)^(9996*k) = 10^(9988*k)*(10^(4*k))^2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hD : (10:ℕ)^(10000*k) = 10^(9996*k)*10^(4*k) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hD, hH]
  rcases lt_or_gt_of_ne hne with h|h
  · refine ⟨2*c*(d-b), Nat.mul_pos (by positivity) (by omega), Nat.mul_le_mul_left _ (by omega), ?_⟩
    intro a ha
    obtain ⟨ha, he⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨ha, ?_⟩
    apply square_shift (d := b) (R := 10^(9988*k)) (by positivity) (by positivity)
    rw [show b+(d-b) = d by omega]
    exact he.symm
  · refine ⟨2*c*(b-d), Nat.mul_pos (by positivity) (by omega), Nat.mul_le_mul_left _ (by omega), ?_⟩
    intro a ha
    obtain ⟨ha, he⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨ha, ?_⟩
    apply square_shift (d := d) (R := 10^(9988*k)) (by positivity) (by positivity)
    rw [show d+(b-d) = b by omega]
    exact he



theorem pair_count (c k b d : ℕ) (hc : 0<c) (hb : b < 10^(4*k)) (hd : d < 10^(4*k)) (hne : b ≠ d) :
    ((Finset.range (10^(9996*k))).filter (fun a =>
      c * (101^k * (a+10^(9996*k)*b))^2 / 10^(10000*k) % 10^(4*k) =
      c * (101^k * (a+10^(9996*k)*d))^2 / 10^(10000*k) % 10^(4*k))).card ≤
      (100*c)*10^(9992*k) := by
  obtain ⟨t,ht,ht',hs⟩ := pair_subset c k b d hc hb hd hne
  have hh : ((10:ℕ)^(4*k))^2 ∣ 10^(9996*k) := by
    rw [← pow_mul]
    apply pow_dvd_pow
    omega
  have hu : Nat.Coprime ((101^k)^2) (10^(9996*k)) := by
    exact (((show Nat.Coprime 101 10 by decide).pow_left k).pow_left 2).pow_right _
  have hdiv : (10:ℕ)^(9996*k)/10^(4*k) = 10^(9992*k) := by
    rw [show 9996*k = 9992*k + 4*k by omega, pow_add, Nat.mul_div_cancel _ (by positivity)]
  exact (Finset.card_le_card hs).trans (by
    simpa only [hdiv] using remainder_bound _ _ _ _ _ (by positivity) hh ht ht' hu)

end Smith
