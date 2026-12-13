import Digits
namespace Smith
open Finset

private theorem close_eq (x y t W : ℕ) (ht : 0<t)
    (hm : x % (W/t+1) = y % (W/t+1)) (hl : x*t ≤ y*t+W) : x ≤ y := by
  have h : x ≤ y + W/t := by
    have hz : (x-y)*t ≤ W := by rw [Nat.sub_mul]; omega
    have := (Nat.le_div_iff_mul_le ht).mpr hz
    omega
  by_contra! hh
  have hy : y/(W/t+1) < x/(W/t+1) := by
    by_contra! he
    have := Nat.mul_le_mul_left (W/t+1) he
    have := Nat.mod_add_div y (W/t+1)
    have := Nat.mod_add_div x (W/t+1)
    omega
  have hl' := Nat.mul_le_mul_left (W/t+1) (show y/(W/t+1)+1 ≤ x/(W/t+1) by omega)
  rw [Nat.mul_add, Nat.mul_one] at hl'
  have := Nat.mod_add_div y (W/t+1)
  have := Nat.mod_add_div x (W/t+1)
  omega

theorem remainder_bound (W H t u c : ℕ) (hw : 0<W) (hh : W^2 ∣ H) (ht : 0<t)
    (ht' : t ≤ 2*c*W) (hu : Nat.Coprime u H) :
    ((Finset.range H).filter (fun a => (u*t*a) % (W^2) < W ∨ W^2 ≤ (u*t*a) % (W^2) + W)).card ≤ (100*c)*(H/W) := by
  obtain ⟨n, rfl⟩ := hh
  let X := fun a => u*a % (W^2*n)
  let Y := fun a => X a * t
  have recov (a : ℕ) : (u*t*a) % (W^2) = Y a % (W^2) := by
    change Nat.ModEq (W^2) (u*t*a) (X a*t)
    rw [mul_right_comm u t a]
    exact ((Nat.mod_modEq (u*a) (W^2*n)).symm.of_dvd (dvd_mul_right _ _)).mul_right t
  let code := fun a => (Y a / W^2, decide (Y a % W^2 < W), X a % (W/t+1))
  apply le_trans (b := ((range (n*t)) ×ˢ ((univ : Finset Bool) ×ˢ range (W/t+1))).card)
  · apply Finset.card_le_card_of_injOn code
    · intro a ha
      have ha' := mem_range.mp (mem_filter.mp ha).1
      have hx : X a < W^2*n := Nat.mod_lt _ (by omega)
      have hy : Y a / W^2 < n*t := by
        rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < W^2), mul_comm (n*t), ← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right hx ht
      exact mem_product.mpr ⟨mem_range.mpr hy, mem_product.mpr ⟨mem_univ _, mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos (W/t)))⟩⟩
    · intro a ha b hb he
      obtain ⟨ha',ha''⟩ := mem_filter.mp ha
      obtain ⟨hb',hb''⟩ := mem_filter.mp hb
      rw [recov] at ha'' hb''
      simp only [code, Prod.mk.injEq, decide_eq_decide] at he
      obtain ⟨hq,hs,hm⟩ := he
      have h1 := Nat.mod_add_div (Y a) (W^2)
      have h2 := Nat.mod_add_div (Y b) (W^2)
      rw [hq] at h1
      have hhmod : Y a % (W^2) ≤ Y b % (W^2) + W ∧ Y b % (W^2) ≤ Y a % (W^2) + W := by
        have ma := Nat.mod_lt (Y a) (by positivity : 0<W^2)
        have mb := Nat.mod_lt (Y b) (by positivity : 0<W^2)
        by_cases ha0 : Y a % W^2 < W
        · have hb0 := hs.mp ha0
          exact ⟨ha0.le.trans (Nat.le_add_left _ _), hb0.le.trans (Nat.le_add_left _ _)⟩
        · have hb0 := mt hs.mpr ha0
          omega
      have hxy : X a = X b := by
        apply le_antisymm
        · apply close_eq _ _ t W ht hm
          change Y a ≤ Y b + W
          have := Nat.add_le_add_right hhmod.1 (W^2*(Y b/W^2))
          omega
        · apply close_eq _ _ t W ht hm.symm
          change Y b ≤ Y a + W
          have := Nat.add_le_add_right hhmod.2 (W^2*(Y b/W^2))
          omega
      have h : Nat.ModEq (W^2*n) (u*a) (u*b) := hxy
      have hab : Nat.ModEq (W^2*n) a b := Nat.ModEq.cancel_left_of_coprime hu.symm h
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp ha'), Nat.mod_eq_of_lt (mem_range.mp hb')] using hab
  · simp only [card_product, card_range, card_univ, Fintype.card_bool]
    have hc : 1 ≤ c := by by_contra! h; have : c = 0 := (by omega); rw [this, mul_zero, zero_mul] at ht'; omega
    have htW := Nat.mul_div_le W t
    have hlow := Nat.mul_le_mul_right W hc
    rw [show W^2*n = W*n*W by ring, Nat.mul_div_cancel _ hw]
    calc
      _ = n*(2*(t*(W/t)+t)) := by ring
      _ ≤ n*(2*(W+2*c*W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add htW ht'))
      _ ≤ n*(2*(c*W+2*c*W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (by simpa using hlow) _))
      _ ≤ _ := by nlinarith [Nat.zero_le (n*c*W)]
end Smith


