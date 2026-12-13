import Base

namespace Israel

private lemma dec_hi (x : ℕ) : x < 10 ^ len x :=
  Nat.lt_base_pow_length_digits (by decide : 1 < 10)

private lemma dec_len_pos {x : ℕ} (hx : 0 < x) : 0 < len x := by
  by_contra! h
  have := dec_hi x
  rw [show len x = 0 by omega, pow_zero] at this
  omega

private lemma end_nonzero (a b w : ℕ) (hw : 0 < w) (hb : ¬10 ∣ b) :
    ¬10 ∣ a * 10^w + b := by
  have h : 10 ∣ a * 10^w := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  exact fun hh => hb ((Nat.dvd_add_right h).mp hh)

theorem suff (n : ℕ) (hn : 0<n) (ht : ¬10 ∣ n) (hg : Good n)
    (loops : ∀ a b c : ℕ, ∃ z : ℕ, F (n*z)-F z = F a-F b-F c) :
    Set.Infinite {m | Solution n m} := by
  obtain ⟨_,p,hp,u,hu⟩ := hg
  let k := 2*len n-1
  have hk : 0 < k := by have := dec_len_pos hn; unfold k; omega
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by intro e; rw [e, mul_zero] at hu; omega)
  have hut : ¬10 ∣ u := fun h => ht (by rw [hu]; exact dvd_mul_of_dvd_right h _)
  obtain ⟨v,hv,hvt,hve⟩ : ∃ v : ℕ, v < 10^k ∧ ¬10 ∣ v ∧ n*v = u*10^k := by
    rcases hp with h|h
    · subst p
      refine ⟨5^k, Nat.pow_lt_pow_left (by decide) (by omega), ?_, ?_⟩
      · intro hh
        have h := Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 10) hh)
        exact (by decide : ¬2 ∣ 5) h
      · change n = 2^k*u at hu
        rw [hu, show 10 = (2:ℕ)*5 by decide, mul_pow]
        ring
    · subst p
      refine ⟨2^k, Nat.pow_lt_pow_left (by decide) (by omega), ?_, ?_⟩
      · intro hh
        have h := (by decide : Nat.Prime 5).dvd_of_dvd_pow (dvd_trans (by decide : 5 ∣ 10) hh)
        exact (by decide : ¬5 ∣ 2) h
      · change n = 5^k*u at hu
        rw [hu, show 10 = (5:ℕ)*2 by decide, mul_pow]
        ring
  obtain ⟨z,hz⟩ := loops (1*10^k+v) n (n*10^(len u)+u)
  rw [F_append 1 v k hv, F_append n u _ (dec_hi u)] at hz
  intro hfin
  obtain ⟨B,hB⟩ := hfin.bddAbove
  let L := max (len (n*z)) (len z) + B
  have hnz : n*z < 10^L := (dec_hi _).trans_le (Nat.pow_le_pow_right (by decide) (by unfold L; omega))
  have hzz : z < 10^L := (dec_hi _).trans_le (Nat.pow_le_pow_right (by decide) (by unfold L; omega))
  let w := len u
  let m := (n*10^L+n*z)*10^w+u
  let X := (1*10^L+z)*10^(w+k)+v
  have hvw : v < 10^(w+k) := hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hsol : Solution n m := by
    refine ⟨by unfold m; omega, end_nonzero _ _ _ (dec_len_pos hu0) hut, X, k, ?_,
      end_nonzero _ _ _ (by omega) hvt, ?_, perm_of_F _ _ _ ?_ ?_⟩
    · have h1 : 0 < 1*10^L+z := by positivity
      exact (Nat.pow_le_pow_right (by decide : 0<10) (by omega : k≤w+k)).trans
        ((Nat.le_mul_of_pos_left _ h1).trans (Nat.le_add_right _ _))
    · unfold X m
      rw [mul_add n _ v, hve, pow_add]
      ring
    · unfold X m
      rw [len_append _ _ _ (by positivity) hvw, len_append _ _ _ (by positivity) (dec_hi u),
          len_append 1 _ _ (by decide) hzz, len_append n _ _ hn hnz]
      have hl : len 1 = 1 := by decide
      have := dec_len_pos hn
      unfold k w
      omega
    · unfold X m
      rw [F_append _ _ _ hvw, F_append _ _ _ (dec_hi u), F_append _ _ _ hzz, F_append _ _ _ hnz]
      rw [sub_eq_iff_eq_add.mp hz]
      abel
  have hb : m ≤ B := hB (show m ∈ {m | Solution n m} from hsol)
  have hL : L < 10^L := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
  have h1 := Nat.le_mul_of_pos_left (10^L) hn
  have h2 := Nat.le_mul_of_pos_right (n*10^L+n*z) (by positivity : 0 < 10^w)
  have h3 : B ≤ L := by unfold L; omega
  unfold m at hb
  omega

end Israel


