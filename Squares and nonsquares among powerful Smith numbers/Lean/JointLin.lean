import LinColl
import LinHist
import LinVar

open Finset

namespace Smith

private theorem lin_abs {K N U : ℕ} {T : ℝ} (hK : 0 < K) (ht : 0 < T)
    (a : ℕ → ℕ → ℕ → ℝ)
    (h : (∑ m ∈ range N, ∑ r ∈ range U, ∑ t ∈ range K, (a m r t)^2)
      ≤ (N:ℝ)*U*T) :
    (∑ m ∈ range N, ∑ r ∈ range U, ∑ t ∈ range K, |a m r t|)
      ≤ (N:ℝ)*U*K*Real.sqrt T := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 ht
  apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.sqrt T by positivity)
  calc
    _ ≤ ∑ m ∈ range N, ∑ r ∈ range U, ∑ t ∈ range K, ((a m r t)^2 + T) := by
      simp only [mul_sum]
      refine sum_le_sum fun m _ => sum_le_sum fun r _ => sum_le_sum fun t _ => ?_
      nlinarith [sq_nonneg (|a m r t| - Real.sqrt T), Real.sq_sqrt ht.le, sq_abs (a m r t)]
    _ = (∑ m ∈ range N, ∑ r ∈ range U, ∑ t ∈ range K, (a m r t)^2) +
        (N:ℝ)*U*K*T := by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
      have hnk : (N:ℝ)*U*T ≤ (N:ℝ)*U*K*T := by
        nlinarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ (N:ℝ)*U*T by positivity)]
      nlinarith [congrArg (fun x : ℝ => (N:ℝ)*U*K*x) (Real.sq_sqrt ht.le)]

theorem joint_lin (N U V L C J : ℕ) (hU : U = L*V) (hd : U ∣ N) (hn : 0<N)
    (hu : 0<U) (hc : 0<C) (hj : 0<J) (x : ℕ → ℕ) (f : ℕ → ℕ → ℂ)
    (hf : ∀ m i, ‖f m i‖ ≤ 1) (B : ℕ) (hb : 0<B) (hdv : B ∣ V) :
    ‖(N:ℂ)⁻¹ * (∑ m ∈ range N, ((J:ℂ)⁻¹ * ∑ j ∈ range J, f m (((x m + j*C*m)%U)/V))) -
      (N:ℂ)⁻¹ * (∑ m ∈ range N, ((L:ℂ)⁻¹ * ∑ i ∈ range L, f m i))‖
      ≤ 100/(B:ℝ) + 100*(L:ℝ)*B*Real.sqrt (1/(J:ℝ)+(C:ℝ)*J/U) := by
  obtain ⟨R,hv⟩ := hdv
  let K := L*B
  have hkr : K*R = U := by rw [hU,hv]; exact Nat.mul_assoc _ _ _
  have hl : 0<L := Nat.pos_of_mul_pos_right (hU ▸ hu : 0<L*V)
  have hk : 0<K := Nat.mul_pos hl hb
  have hr : 0<R := Nat.pos_of_mul_pos_left (hkr.symm ▸ hu : 0<K*R)
  let y (m r j : ℕ) := (r+j*C*m)%U
  let z (m r j : ℕ) := y m r j/R
  have hz : ∀ m r j, z m r j < K := by
    intro m r j
    exact (Nat.div_lt_iff_lt_mul hr).2 (by rw [hkr]; exact Nat.mod_lt _ hu)
  let E := (C:ℝ)*J/U
  let T := 1/(J:ℝ)+E
  have he : 0≤E := by unfold E; positivity
  have ht : 0<T := by unfold T; positivity
  let a (m r t : ℕ) := ((∑ j ∈ range J, if z m r j=t then (1:ℝ) else 0) / J)-1/(K:ℝ)
  have ha : (∑ m ∈ range N, ∑ r ∈ range U, ∑ t ∈ range K, |a m r t|) ≤
      (N:ℝ)*U*K*Real.sqrt T := by
    apply lin_abs hk ht
    exact lin_var hj hk hn hu he z hz fun j k hjk hkj => lin_coll hjk hkj hkr hd hu hn hc
  let g (m : ℕ) := (J:ℂ)⁻¹ * (∑ j ∈ range J, f m (((x m + j*C*m)%U)/V)) -
      (L:ℂ)⁻¹ * (∑ i ∈ range L, f m i)
  have hg : ∀ m r, r<U → ‖g m‖ ≤ 4/(B:ℝ)+4*∑ t ∈ range K, |a m r t| := by
    intro m r hru
    have hx (j : ℕ) : (x m + j*C*m)%U = ((x m + (U-r)) + y m r j)%U := by
      unfold y
      rw [Nat.add_mod_mod, show x m + (U-r) + (r+j*C*m) = x m + j*C*m + U by omega,
        Nat.add_mod_right]
    unfold g
    simp_rw [hx]
    exact lin_hist J K L B U V R (x m + (U-r)) rfl hkr.symm hv hj hl hb hr (y m r)
      (fun _ _ => Nat.mod_lt _ hu) (f m) (hf m)
  have hh : (U:ℝ)*(∑ m ∈ range N, ‖g m‖) ≤
      (N:ℝ)*U*(4/(B:ℝ)) + 4*((N:ℝ)*U*K*Real.sqrt T) := by
    calc
      _ = ∑ m ∈ range N, ∑ _r ∈ range U, ‖g m‖ := by
        simp only [sum_const, card_range, nsmul_eq_mul, mul_sum]
      _ ≤ ∑ m ∈ range N, ∑ r ∈ range U, (4/(B:ℝ)+4*∑ t ∈ range K, |a m r t|) :=
        sum_le_sum fun m _ => sum_le_sum fun r hr' => hg m r (mem_range.mp hr')
      _ = (N:ℝ)*U*(4/(B:ℝ)) + 4*(∑ m ∈ range N, ∑ r ∈ range U, ∑ t ∈ range K, |a m r t|) := by
        simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
        ring
      _ ≤ _ := by gcongr
  rw [← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  change (N:ℝ)⁻¹ * ‖∑ m ∈ range N, g m‖ ≤ _
  apply (inv_mul_le_iff₀ (by positivity : (0:ℝ)<N)).2
  refine (norm_sum_le _ _).trans ?_
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<U by positivity)
  apply hh.trans
  change _ ≤ (U:ℝ)*(N*(100/(B:ℝ) + 100*(L:ℝ)*B*Real.sqrt T))
  simp only [K,Nat.cast_mul]
  have h1 : (N:ℝ)*U*(4/(B:ℝ)) ≤ (N:ℝ)*U*(100/(B:ℝ)) := by gcongr; norm_num
  have h2 : 0 ≤ (N:ℝ)*U*L*B*Real.sqrt T := by positivity
  linarith
end Smith

