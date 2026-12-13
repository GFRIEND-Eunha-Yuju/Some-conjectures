import Mathlib

open Finset
namespace Smith

private lemma cyc (n t : ℕ) (f : ℕ → ℝ) (h : ∀ i, f (i+n) = f i) :
    (∑ i ∈ range n, f (i+t)) = ∑ i ∈ range n, f i := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hh := sum_range_succ (fun i => f (i+t)) n
    rw [sum_range_succ'] at hh
    simp only [show ∀ i : ℕ, i + 1 + t = i + (t+1) by intros; omega,
      zero_add, Nat.add_comm n t, h t, ih] at hh
    exact add_right_cancel hh

private lemma small_count {N U D R z : ℕ} (hU : 0 < U) (hd : U ∣ N)
    (hD : 0 < D) (hz : z < D) :
    (∑ m ∈ range N, if (z + D*m)%U < R then (1 : ℝ) else 0) ≤
      (N : ℝ) * ((R:ℝ)+D) / U := by
  obtain ⟨a,rfl⟩ := hd
  let s := (range (U*a)).filter fun m => (z+D*m)%U < R
  let g := fun m : ℕ => ((z+D*m)/U, ((z+D*m)%U)/D)
  have hb : s.card ≤ ((range (D*a)) ×ˢ (range (R/D+1))).card := by
    apply card_le_card_of_injOn g
    · intro m hm
      obtain ⟨hm,hr⟩ := mem_filter.mp hm
      simp only [Finset.mem_coe, mem_product, mem_range, g]
      constructor
      · rw [Nat.div_lt_iff_lt_mul hU]
        calc
          _ < D*(m+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          _ ≤ D*(U*a) := Nat.mul_le_mul_left _ (mem_range.mp hm)
          _ = _ := by ring
      · exact Nat.lt_succ_of_le (Nat.div_le_div_right hr.le)
    · intro m _ n _ h
      obtain ⟨hq,hr⟩ := Prod.mk.inj h
      have hh : ∀ x y : ℕ, (z+D*x)/U = (z+D*y)/U →
          ((z+D*x)%U)/D = ((z+D*y)%U)/D → x ≤ y := by
        intro x y h1 h2
        by_contra! hxy
        have hy : D*y + D ≤ D*x := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left D hxy
        have h3 := Nat.mod_add_div (z+D*x) U
        rw [h1] at h3
        have h4 := Nat.mod_add_div (z+D*y) U
        have h5 := Nat.mod_add_div ((z+D*x)%U) D
        rw [h2] at h5
        have h6 := Nat.mod_add_div ((z+D*y)%U) D
        have h7 := Nat.mod_lt ((z+D*x)%U) hD
        omega
      exact le_antisymm (hh m n hq hr) (hh n m hq.symm hr.symm)
  rw [card_product, card_range, card_range] at hb
  have hb' : s.card ≤ a*(R+D) := by
    refine hb.trans ?_
    have := Nat.mul_div_le R D
    calc
      _ = a * (D*(R/D)+D) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  rw [← sum_filter]
  change (∑ _ ∈ s, (1:ℝ)) ≤ _
  rw [sum_const, nsmul_eq_mul, mul_one, le_div_iff₀ (by positivity : (0:ℝ)<U)]
  push_cast
  calc
    _ ≤ (a:ℝ)*(R+D)*U := by exact_mod_cast Nat.mul_le_mul_right U hb'
    _ = _ := by ring

private lemma strip {U N D R r : ℕ} (hU : 0 < U) (hd : U ∣ N)
    (hD : 0 < D) (hR : 0 < R) (_hr : r < U) :
    (∑ m ∈ range N, if r/R = (r + D*m)%U/R then (1 : ℝ) else 0) ≤
      (N : ℝ) * ((R:ℝ)+D) / U := by
  let f := fun m : ℕ => if (r%R%D + D*m)%U < R then (1:ℝ) else 0
  have hf : ∀ m, f (m+N) = f m := by
    intro m
    dsimp [f]
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_right hd D), add_zero, Nat.mod_mod]
  apply le_trans _ (small_count (R:=R) hU hd hD (Nat.mod_lt (r%R) hD))
  change _ ≤ ∑ m ∈ range N, f m
  rw [← cyc N (r%R/D) f hf]
  refine sum_le_sum fun m _ => ?_
  dsimp [f]
  have he : r % R % D + D*(m+r%R/D) = r%R+D*m := by
    rw [Nat.mul_add]
    have := Nat.mod_add_div (r%R) D
    omega
  rw [he]
  split_ifs with hh hhh
  · exact le_rfl
  · exfalso
    have hg : r%R + D*m = (r+D*m)%U%R + U*((r+D*m)/U) := by
      have ha := Nat.mod_add_div r R
      rw [hh] at ha
      have hb := Nat.mod_add_div ((r+D*m)%U) R
      have hc := Nat.mod_add_div (r+D*m) U
      omega
    have hu := Nat.mod_lt (r+D*m) hU
    have hx := Nat.mod_le ((r+D*m)%U) R
    rw [hg, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx.trans_lt hu)] at hhh
    exact hhh (Nat.mod_lt _ hR)
  all_goals norm_num

theorem lin_coll {j k J K R U N C : ℕ} (hjk : j < k) (hk : k < J) (hu : K * R = U)
    (hd : U ∣ N) (hU : 0 < U) (hn : 0 < N) (hc : 0 < C) :
    (∑ m ∈ range N, ∑ r ∈ range U, if (r+j*C*m)%U/R=(r+k*C*m)%U/R then (1 : ℝ) else 0)
    ≤ (N:ℝ) * U * (1/(K:ℝ)+(C:ℝ)*J/U) := by
  let D := (k-j)*C
  have hD : 0 < D := Nat.mul_pos (by omega) hc
  have hR : 0 < R := Nat.pos_of_ne_zero (by intro h; simp [h] at hu; omega)
  have hK : 0 < K := Nat.pos_of_ne_zero (by intro h; simp [h] at hu; omega)
  have hl : D ≤ C*J := by rw [Nat.mul_comm C]; exact Nat.mul_le_mul_right C (by omega)
  calc
    _ = ∑ m ∈ range N, ∑ r ∈ range U, if r/R = (r+D*m)%U/R then (1:ℝ) else 0 := by
      refine sum_congr rfl fun m _ => ?_
      let f := fun r : ℕ => if r%U/R=(r+D*m)%U/R then (1:ℝ) else 0
      have hf : ∀ r, f (r+U) = f r := by
        intro r
        dsimp [f]
        rw [Nat.add_mod_right, Nat.add_right_comm r U, Nat.add_mod_right]
      refine Eq.trans ?_ ((cyc U (j*C*m) f hf).trans ?_)
      · refine sum_congr rfl fun r _ => ?_
        have he : r+j*C*m+D*m=r+k*C*m := by
          dsimp [D]
          rw [Nat.add_assoc, ← Nat.add_mul, ← Nat.add_mul, Nat.add_sub_of_le hjk.le]
        simp only [f, he]
      · exact sum_congr rfl fun r hr => by simp only [f, Nat.mod_eq_of_lt (mem_range.mp hr)]
    _ ≤ ∑ _ ∈ range U, (N : ℝ) * ((R:ℝ)+D) / U := by
      rw [sum_comm]
      exact sum_le_sum fun r hr => strip hU hd hD hR (mem_range.mp hr)
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      have h1 : (D : ℝ) ≤ C*(J:ℝ) := by exact_mod_cast hl
      have h2 : (K:ℝ)*R=U := by exact_mod_cast hu
      have h3 : 1/(K:ℝ)=(R:ℝ)/U := by field_simp; nlinarith
      rw [h3, ← add_div]
      calc
        _ ≤ (U:ℝ) * ((N:ℝ)*((R:ℝ)+C*J)/U) := by gcongr
        _ = _ := by ring

end Smith
