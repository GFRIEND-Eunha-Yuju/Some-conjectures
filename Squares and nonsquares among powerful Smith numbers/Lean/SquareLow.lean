import LowPrime

namespace Smith

open Finset

private theorem mod_same_half {u v n : ℕ} (hn : 0 < n)
    (hs : (u ≡ v [MOD n]) ∨ (u+v ≡ 0 [MOD n]))
    (he : decide (u % n ≤ n/2) = decide (v % n ≤ n/2)) :
    u ≡ v [MOD n] := by
  rcases hs with h | h
  · exact h
  have hh : (u % n ≤ n/2) ↔ (v % n ≤ n/2) := by simpa using he
  have hu := Nat.mod_lt u hn
  have hv := Nat.mod_lt v hn
  have hz : (u % n + v % n) % n = 0 := by
    rw [← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp h)
  change u % n = v % n
  by_cases hs : u % n + v % n < n
  · rw [Nat.mod_eq_of_lt hs] at hz
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ u % n + v % n),
      Nat.mod_eq_of_lt (by omega : u % n + v % n - n < n)] at hz
    omega

private theorem tenPower (p L R : ℕ) (hp : p ∣ 10) :
    p ^ R ∣ 10 ^ L ∨ L < R := by
  rcases lt_or_ge L R with h | h
  · exact .inr h
  · exact .inl ((pow_dvd_pow_of_dvd hp R).trans (pow_dvd_pow 10 h))

private theorem low_one (p L R c k m n : ℕ) (hp : p.Prime) (ht : p ∣ 10)
    (hp' : p.Coprime 101) (hm : ¬ p^R ∣ m)
    (heq : c * (101^k * m)^2 ≡ c * (101^k * n)^2 [MOD 10^L])
    (hhalf : decide (2*c*10^R*m % p^L ≤ p^L/2) =
             decide (2*c*10^R*n % p^L ≤ p^L/2)) :
    2*c*10^R*m ≡ 2*c*10^R*n [MOD p^L] := by
  have hp0 := hp.pos
  refine mod_same_half (by positivity) ?_ hhalf
  obtain ⟨d, hd⟩ := pow_dvd_pow_of_dvd ht R
  have h := low_prime p L R c k m n hp hp' hm (heq.of_dvd (pow_dvd_pow_of_dvd ht L))
  rw [hd, ← mul_assoc (2*c) (p^R) d, mul_right_comm (2*c*p^R) d m,
    mul_right_comm (2*c*p^R) d n]
  rcases h with h | h
  · exact .inl (h.mul_right d)
  · right
    rw [← add_mul]
    simpa only [zero_mul] using h.mul_right d

private theorem low_discard (N d : ℕ) (hd : 0 < d) (h : d ∣ N) :
    ((range N).filter (fun m => d ∣ m)).card ≤ N/d := by
  have hmap : ((range N).filter (fun m => d ∣ m)).card ≤ (range (N/d)).card := by
    apply card_le_card_of_injOn (fun m => m/d)
    · intro m hm
      obtain ⟨hmn, hdm⟩ := mem_filter.mp hm
      apply mem_range.mpr
      apply (Nat.mul_lt_mul_left hd).mp
      rw [Nat.mul_div_cancel' hdm, Nat.mul_div_cancel' h]
      exact mem_range.mp hmn
    · intro m hm n hn hmn
      have h1 := (mem_filter.mp hm).2
      have h2 := (mem_filter.mp hn).2
      change m / d = n / d at hmn
      exact (Nat.mul_div_cancel' h1).symm.trans
        ((congrArg (d * ·) hmn).trans (Nat.mul_div_cancel' h2))
  simpa using hmap

private theorem low_good (L c R k : ℕ) (hc : 0<c) (B : Finset ℕ) :
    ((range (10^L)).filter (fun m => c * (101^k * m)^2 % 10^L ∈ B ∧
      ¬ 2^R ∣ m ∧ ¬ 5^R ∣ m)).card ≤ (100*c*10^R)*B.card := by
  let a := 2*c*10^R
  have ha : 0 < a := by unfold a; positivity
  let tag (p m : ℕ) := decide (a*m % p^L ≤ p^L / 2)
  let f (m : ℕ) := (c * (101^k * m)^2 % 10^L, tag 2 m, tag 5 m, a*m / 10^L)
  let s := B ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset Bool) ×ˢ range a
  refine le_trans (b := s.card) ?_ ?_
  · apply card_le_card_of_injOn f
    · intro m hm
      obtain ⟨hmn, hmb, _, _⟩ := mem_filter.mp hm
      have hq : a*m / 10^L < a :=
        (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^L)).mpr
          ((Nat.mul_lt_mul_left ha).mpr (mem_range.mp hmn))
      simp [s, f, hmb, hq]
    · intro m hm n _ h
      obtain ⟨_, _, h2, h5⟩ := mem_filter.mp hm
      simp only [f, Prod.mk.injEq] at h
      obtain ⟨he, h2e, h5e, hq⟩ := h
      have hu : a*m ≡ a*n [MOD 2^L] :=
        low_one 2 L R c k m n (by decide) (by decide) (by decide) h2 he h2e
      have hv : a*m ≡ a*n [MOD 5^L] :=
        low_one 5 L R c k m n (by decide) (by decide) (by decide) h5 he h5e
      have hu' : a*m % 10^L = a*n % 10^L := by
        change a*m ≡ a*n [MOD 10^L]
        rw [show (10:ℕ)^L = 2^L*5^L by rw [← mul_pow]; rfl]
        apply (Nat.modEq_and_modEq_iff_modEq_mul
          (((by decide : Nat.Coprime 2 5).pow_left L).pow_right L)).mp
        exact ⟨hu, hv⟩
      apply Nat.eq_of_mul_eq_mul_left ha
      calc
        a*m = a*m % 10^L + 10^L*(a*m / 10^L) := (Nat.mod_add_div _ _).symm
        _ = a*n % 10^L + 10^L*(a*n / 10^L) := by rw [hu', hq]
        _ = a*n := Nat.mod_add_div _ _
  · simp only [s, card_product, card_univ, Fintype.card_bool, card_range, a]
    nlinarith [Nat.zero_le (c*10^R*B.card)]

theorem low_count (c R k : ℕ) (hc : 0<c) (hR : 0<R) (hk : R ≤ k) (B : Finset ℕ) :
    ((Finset.range (10^(10000*k))).filter (fun m =>
      c * (101^k * m)^2 % 10^(10000*k) ∈ B)).card ≤
    2*(10^(10000*k)/2^R) + (100*c*10^R)*B.card := by
  let L := 10000*k
  have hL : R ≤ L := by unfold L; omega
  have h2 := low_discard (10^L) (2^R) (by positivity)
    ((tenPower 2 L R (by decide)).resolve_right (not_lt.mpr hL))
  have h5 := low_discard (10^L) (5^R) (by positivity)
    ((tenPower 5 L R (by decide)).resolve_right (not_lt.mpr hL))
  have h5' := h5.trans (Nat.div_le_div_left (Nat.pow_le_pow_left (by decide : 2 ≤ 5) R)
    (by positivity))
  let d (p : ℕ) := (range (10^L)).filter (fun m => p^R ∣ m)
  let g := (range (10^L)).filter (fun m => c * (101^k * m)^2 % 10^L ∈ B ∧
    ¬ 2^R ∣ m ∧ ¬ 5^R ∣ m)
  refine le_trans (b := ((d 2 ∪ d 5) ∪ g).card) (card_le_card ?_) ?_
  · intro m hm
    obtain ⟨hmr, hmb⟩ := mem_filter.mp hm
    by_cases hd2 : 2^R ∣ m
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hmr, hd2⟩))
    by_cases hd5 : 5^R ∣ m
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hmr, hd5⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hmr, hmb, hd2, hd5⟩)
  · rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add h2 h5')) (low_good L c R k hc B))

end Smith

