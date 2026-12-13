import JointStable
import JointJump
namespace Smith

private theorem witness {c : ℕ} (hu : c.Coprime 10) (k : ℕ) :
    ∃ n : ℕ, (c*n+1) % 10^(k+1) = 10^k := by
  have h := (hu.pow_right (k+1))
  let z := ZMod.unitOfCoprime c h
  let x : ZMod (10^(k+1)) := ↑(z⁻¹) * (10^k-1)
  refine ⟨x.val, ?_⟩
  have he : ((c*x.val+1 : ℕ) : ZMod (10^(k+1))) = ((10^k : ℕ) : ZMod (10^(k+1))) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    change (z : ZMod (10^(k+1))) * (↑(z⁻¹) * (10^k-1)) + 1 = 10^k
    rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
  have hh := congrArg ZMod.val he
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (show 10^k < 10^(k+1) by
    exact Nat.pow_lt_pow_right (by decide) (by omega))] at hh
  exact hh

theorem joint_nonlin
    (D : ℕ) (hD : D = 1 ∨ D = 27) (t : Fin 14 → ℕ) (ht : ∀ i, (t i).Prime)
    (hlt : ∀ i, 5 < t i) (hi : Function.Injective t) (a : Fin 14 → ZMod 14)
    (ha : a ≠ 0) :
    ∃ b : ℕ, 1 < b ∧ ZMod.stdAddChar (∑ i, a i * (S (D*t i^2*b) : ZMod 14)) ≠
    (ZMod.stdAddChar (∑ i, a i * (S (D*t i^2) : ZMod 14)))^b := by
  classical
  let c := fun i => D*t i^2
  have hD0 : 0 < D := by omega
  have hc (i) : 0 < c i := Nat.mul_pos hD0 (pow_pos (ht i).pos _)
  obtain ⟨i, he⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  have hu : (c i).Coprime 10 := by
    have ht10 : (t i).Coprime 10 := by
      rw [(ht i).coprime_iff_not_dvd]
      intro h
      rcases (ht i).dvd_mul.mp (show t i ∣ 2*5 from h) with h|h
      · have := Nat.le_of_dvd (by decide : 0 < 2) h; have := hlt i; omega
      · have := Nat.le_of_dvd (by decide : 0 < 5) h; have := hlt i; omega
    have hd : D.Coprime 10 := by rcases hD with rfl|rfl <;> decide
    exact hd.mul_left (ht10.pow_left 2)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (c i * ∑ j, c j) (by decide : (1 : ℕ) < 10)
  have hb (j) : c i * c j < 10^k := lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))) hk
  obtain ⟨n, hn⟩ := witness hu k
  obtain ⟨m, hm⟩ := witness hu (k+1)
  let T := fun b : ℕ => ∑ j, a j * (S (c j * b) : ZMod 14)
  by_contra! h
  have hlin (b : ℕ) : T b = b • T 1 := by
    by_cases h1 : 1 < b
    · apply ZMod.injective_stdAddChar
      rw [AddChar.map_nsmul_eq_pow]
      simpa [T,c] using h b h1
    interval_cases b <;> simp [T]
  have eq : T (n+1) + T m - (T n + T (m+1)) = 0 := by
    rw [hlin (n+1), hlin m, hlin n, hlin (m+1), add_smul, add_smul, one_smul]; abel
  unfold T at eq
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i] at eq
  · have ej := jump (hc i) (lt_of_le_of_lt (Nat.le_mul_of_pos_right (c i) (hc i)) (hb i)) hn hm
    have ej' := congrArg (Nat.cast : ℕ → ZMod 14) ej
    push_cast at ej'
    rw [← mul_add, ← mul_add, ej', mul_add, add_sub_cancel_left] at eq
    have hz := congrArg (fun x : ZMod 14 => x * 11) eq
    simp only [mul_assoc, zero_mul] at hz
    rw [show (9 : ZMod 14)*11 = 1 by decide, mul_one] at hz
    exact he hz
  · intro j _ hj
    have hnd : ¬ c i ∣ c j := by
      intro hh
      have hpow := Nat.dvd_of_mul_dvd_mul_left hD0 hh
      have hp := (ht i).dvd_of_dvd_pow (dvd_trans (dvd_pow_self (t i) (by decide : 2 ≠ 0)) hpow)
      exact hj (hi ((Nat.prime_dvd_prime_iff_eq (ht i) (ht j)).mp hp).symm)
    have hdv {x r : ℕ} (hr : (x : ℕ) % 10^(r+1) = 10^r) : 10^r ∣ x := by
      rw [← Nat.mod_add_div x (10^(r+1)), hr]
      exact dvd_add dvd_rfl (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
    have ej := stable (hc i) (hc j) hnd (hb j) hu (hdv hn)
      (dvd_trans (pow_dvd_pow _ (by omega : k ≤ k+1)) (hdv hm))
    have ej' := congrArg (Nat.cast : ℕ → ZMod 14) ej
    push_cast at ej'
    rw [← mul_add, ← mul_add, ej', sub_self]
  · simp

end Smith

