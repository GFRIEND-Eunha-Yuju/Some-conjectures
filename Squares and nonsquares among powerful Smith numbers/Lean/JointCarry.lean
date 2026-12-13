import Digits

namespace Smith
set_option maxHeartbeats 800000

private theorem carry_split (n M V e : ℕ)
    (pM : ∃ j : ℕ, M = 10^j) (pV : ∃ j : ℕ, V = 10^j)
    (h : n%M * V + e < M * V) :
    S (n * V + e) = S (n/M) + S (n%M * V + e) := by
  have eq : n * V + e = n/M * (M*V) + (n%M * V + e) := by
    calc
      _ = (n%M + M * (n/M)) * V + e := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [eq]
  obtain ⟨i, rfl⟩ := pM
  obtain ⟨j, rfl⟩ := pV
  rw [← pow_add] at h ⊢
  exact S_append h

private theorem carry_simple (n M : ℕ) (pM : ∃ j : ℕ, M = 10^j)
    (hM : 0 < M) : S n = S (n/M) + S (n%M) := by
  simpa using carry_split n M 1 0 pM ⟨0,rfl⟩ (by simpa using Nat.mod_lt n hM)

private theorem carry_pair (p q M V e : ℕ)
    (pM : ∃ j : ℕ, M = 10^j) (pV : ∃ j : ℕ, V = 10^j)
    (hM : 0 < M) (hpq : p%M = q%M) (hp : p%M * V + e < M * V) :
    S (p * V + e) + S q = S (q * V + e) + S p := by
  have hq := hp
  rw [hpq] at hq
  rw [carry_split p M V e pM pV hp, carry_split q M V e pM pV hq,
      carry_simple p M pM hM, carry_simple q M pM hM, hpq]
  omega

private theorem carry_high (c Q r u t : ℕ) (pq : ∃ n : ℕ, Q = 10^n)
    (hq : 0 < Q) (eq : r%Q = u%Q)
    (h : u%Q + t < Q) (hc : (c*u)%Q + c*t < Q) :
    S (c*(r+t)) + S (c*(u%Q)) = S (c*r) + S (c*((u+t)%Q)) := by
  have ec : (c*r)%Q = (c*(u%Q))%Q := by
    rw [Nat.mul_mod_mod, Nat.mul_mod c r Q, Nat.mul_mod c u Q, eq]
  have h' : (c*r)%Q + c*t < Q := by
    rw [ec, Nat.mul_mod_mod]
    exact hc
  have ep := carry_pair (c*r) (c*(u%Q)) Q 1 (c*t) pq ⟨0,rfl⟩ hq ec
    (by simpa using h')
  simp only [mul_one] at ep
  rw [← Nat.mod_add_mod u Q t, Nat.mod_eq_of_lt h, mul_add, mul_add c (u%Q), add_comm (S (c*r))]
  exact ep

private theorem carry_low (c V K r w u e : ℕ)
    (pv : ∃ n : ℕ, V = 10^n) (pk : ∃ n : ℕ, K = 10^n)
    (hv : 0 < V) (hk : 0 < K) (hr : r%K = u%K) (hw : K ∣ w)
    (hu : c*u%K + 4*c < K) (he : e < 4*V) :
    S (c*(r*V+e)) + S (c*(r+w)) = S (c*((r+w)*V+e)) + S (c*r) := by
  have ec : (c*r)%K = (c*u)%K := by
    rw [Nat.mul_mod c r K, Nat.mul_mod c u K, hr]
  have ee : (c*r)%K = (c*(r+w))%K := by
    rw [mul_add, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hw c),
        add_zero, Nat.mod_mod]
  have hh : (c*r)%K * V + c*e < K * V := by
    rw [ec]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right hu hv)
    rw [add_mul, mul_assoc 4 c, mul_left_comm 4 c]
    exact add_le_add le_rfl (Nat.mul_le_mul_left c he.le)
  rw [mul_add c, mul_add c ((r+w)*V), ← mul_assoc c r V, ← mul_assoc c (r+w) V]
  exact carry_pair _ _ K V _ pk pv hk ee hh

theorem joint_carry (c V K Q x y z d X Y Z D : ℕ)
    (hv : 0 < V) (hk : 0 < K) (hq : 0 < Q) (hKQ : K ∣ Q)
    (hz : V*K ∣ z) (hd : d = V*D) (hD : K ∣ D) (hX : X = x/V%Q)
    (hY : Y*V ≤ y) (hy : y < (Y+2)*V) (hZ : Z = z/V%Q)
    (hh : ∀ u ∈ [X,X+Z], (u%Q)+Y+D+4 < Q ∧ (c*u)%Q+c*(Y+D+4)<Q)
    (hl : ∀ u ∈ [X,X+Y], c*u%K+4*c<K)
    (pv : ∃ n : ℕ, V = 10^n) (pk : ∃ n : ℕ, K = 10^n)
    (pq : ∃ n : ℕ, Q = 10^n) :
    S (c*x) + S (c*(x+y+z+d)) + S (c*((X+Y)%Q)) + S (c*((X+Z)%Q)) =
    S (c*(x+y)) + S (c*(x+z)) + S (c*X) + S (c*((X+Y+Z+D)%Q)) := by
  have hXlt : X < Q := by rw [hX]; exact Nat.mod_lt _ hq
  obtain ⟨ha,ha'⟩ := hh X (by simp)
  obtain ⟨hb,hb'⟩ := hh (X+Z) (by simp)
  have h0 := carry_high c Q (x/V) X Y pq hq
    (by rw [hX, Nat.mod_mod]) (by omega)
    (by rw [mul_add, mul_add c Y] at ha'; omega)
  rw [Nat.mod_eq_of_lt hXlt] at h0
  have h1 := carry_high c Q (x/V+z/V) (X+Z) (Y+D) pq hq
    (by rw [hX,hZ,← Nat.add_mod]) (by omega)
    (by rw [mul_add c (Y+D) 4] at hb'; omega)
  rw [show X+Z+(Y+D) = X+Y+Z+D by omega] at h1
  have hzx : K ∣ z/V := by
    obtain ⟨w, hw⟩ := hz
    rw [hw, mul_assoc, Nat.mul_div_cancel_left _ hv]
    exact dvd_mul_right _ _
  have hzr : z/V * V = z := Nat.div_mul_cancel (dvd_trans (dvd_mul_right V K) hz)
  have hx : x/V%K = X%K := by rw [hX, Nat.mod_mod_of_dvd _ hKQ]
  have hxm := Nat.mod_lt x hv
  have he : x/V*V + x%V = x := by rw [mul_comm, add_comm, Nat.mod_add_div]
  have h2 := carry_low c V K (x/V) (z/V) X (x%V) pv pk hv hk hx hzx
    (hl X (by simp)) (by omega)
  rw [show (x/V+z/V)*V + x%V = x+z by rw [add_mul,hzr]; omega, he] at h2
  have h3 := carry_low c V K (x/V+Y) (z/V+D) (X+Y) (x%V+(y-Y*V))
    pv pk hv hk (by rw [Nat.add_mod (x/V), Nat.add_mod X, hx])
    (dvd_add hzx hD) (hl (X+Y) (by simp)) (by rw [add_mul] at hy; omega)
  rw [show (x/V+Y+(z/V+D))*V + (x%V+(y-Y*V)) = x+y+z+d by
        rw [add_mul,add_mul,add_mul,hzr,hd,mul_comm V D]; omega,
      show (x/V+Y)*V + (x%V+(y-Y*V)) = x+y by rw [add_mul]; omega,
      show x/V+Y+(z/V+D) = x/V+z/V+(Y+D) by omega] at h3
  omega

end Smith

