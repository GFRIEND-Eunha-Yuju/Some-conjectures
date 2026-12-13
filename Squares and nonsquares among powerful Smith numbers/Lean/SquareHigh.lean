import Digits

namespace Smith
open Finset

private theorem high_step {A D N M x y : ℕ} (hD : 0 < D) (hN : 0 < N)
    (hM : 0 < M) (hA : D ≤ A) (hx : N / M ≤ x) (hy : x + M ≤ y) :
    A * x^2 / (N * D) < A * y^2 / (N * D) := by
  have hl : N < (x+1)*M := (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_of_le hx)
  have hu : x^2 + N ≤ y^2 := by
    calc
      x^2 + N ≤ x^2 + (x+1)*M := Nat.add_le_add_left hl.le _
      _ ≤ (x+M)^2 := by nlinarith [Nat.mul_le_mul_left M hM]
      _ ≤ y^2 := Nat.pow_le_pow_left hy _
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hN hD)).mpr
  rw [Nat.succ_mul]
  calc
    _ ≤ A * x^2 + N * A := Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left N hA)
    _ = A * (x^2 + N) := by ring
    _ ≤ A * y^2 := Nat.mul_le_mul_left A hu

private theorem high_window (A D N M : ℕ) (hD : 0 < D) (hN : 0 < N)
    (hM : 0 < M) (hA : D ≤ A) (hA' : A < D * 10) (B : Finset ℕ) :
    ((range N).filter (fun m => A * m^2 / (N * D) % N ∈ B)).card ≤
      N / M + 10*M*B.card := by
  let q (m : ℕ) := A * m^2 / (N * D)
  have qlt (m : ℕ) (hm : m < N) : q m / N < 10 := by
    apply (Nat.div_lt_iff_lt_mul hN).mpr
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hN hD)).mpr
    calc
      A * m^2 ≤ A * N^2 := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hm.le _)
      _ < D * 10 * N^2 := Nat.mul_lt_mul_of_pos_right hA' (by positivity)
      _ = 10 * N * (N * D) := by ring
  let s := (range N).filter (fun m => q m % N ∈ B)
  let t := s.filter (fun m => N/M ≤ m)
  have sub : s ⊆ range (N/M) ∪ t := by
    intro x hx
    rcases lt_or_ge x (N/M) with h|h
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  let f (m : ℕ) := (q m / N, m % M, q m % N)
  have inj : Set.InjOn f (↑t) := by
    intro x hx y hy he
    have he' : q x / N = q y / N ∧ x % M = y % M ∧ q x % N = q y % N := by
      simpa only [f, Prod.mk.injEq] using he
    have eq : q x = q y := by
      calc
        q x = N * (q x / N) + q x % N := (Nat.div_add_mod _ _).symm
        _ = q y := by rw [he'.1, he'.2.2, Nat.div_add_mod]
    have gap (a b : ℕ) (ha : a < b) (hb : a % M = b % M) : a+M ≤ b := by
      have hlt : a/M < b/M := by
        by_contra! h
        have hmul := Nat.mul_le_mul_left M h
        have e₁ := Nat.div_add_mod a M
        have e₂ := Nat.div_add_mod b M
        omega
      have hm := Nat.mul_le_mul_left M hlt
      rw [Nat.mul_succ] at hm
      have e₁ := Nat.div_add_mod a M
      have e₂ := Nat.div_add_mod b M
      omega
    rcases lt_trichotomy x y with h|h|h
    · exact False.elim ((high_step hD hN hM hA (mem_filter.mp hx).2
        (gap x y h he'.2.1)).ne eq)
    · exact h
    · exact False.elim ((high_step hD hN hM hA (mem_filter.mp hy).2
        (gap y x h he'.2.1.symm)).ne eq.symm)
  have ht : t.card ≤ (range 10 ×ˢ (range M ×ˢ B)).card := by
    apply Finset.card_le_card_of_injOn f _ inj
    intro x hx
    have h := mem_filter.mp (mem_filter.mp hx).1
    exact mem_product.mpr ⟨mem_range.mpr (qlt x (mem_range.mp h.1)),
      mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt x hM), h.2⟩⟩
  simp only [card_product, card_range, ← mul_assoc] at ht
  calc
    s.card ≤ _ := card_le_card sub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add (card_range _).le ht

theorem high_count (c R k : ℕ) (hc : 0<c) (_hR : 0<R) (_hk : R ≤ k)
    (d : ℕ) (hd : 10^d ≤ c*101^(2*k)) (hd' : c*101^(2*k)<10^(d+1)) (B : Finset ℕ) :
    ((Finset.range (10^(10000*k))).filter (fun m =>
      c * (101^k * m)^2 / 10^(10000*k+d) % 10^(10000*k) ∈ B)).card ≤
      2*(10^(10000*k)/2^R) + (100*c*2^R)*B.card := by
  rw [pow_succ] at hd'
  have h := high_window _ _ (10^(10000*k)) (2^R) (by positivity) (by positivity)
    (by positivity) hd hd' B
  have he (m : ℕ) : c * (101^k * m)^2 = c * 101^(2*k) * m^2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, mul_assoc]
  simp only [he, pow_add]
  refine h.trans (Nat.add_le_add (by omega) ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

end Smith

