import Base408
open PowerSeries
noncomputable section
namespace Q408
def G (m : ℕ) : PowerSeries ℚ := (((1-X-X^2 : PowerSeries ℚ)⁻¹)*X)^m
def a (r : ℕ) (n : ℤ) : ℚ :=
  if 0 ≤ n then coeff n.toNat (G (r+1))
  else (-1 : ℚ)^(-n+1) * coeff (-n).toNat (G (r+1))

private theorem atNat (r n : ℕ) : a r n = coeff n (G (r+1)) := by simp [a]

private theorem small (r n : ℕ) (h : n ≤ r) : a r n = 0 := by
  rw [atNat, G, mul_pow, coeff_mul_X_pow']
  simp [show ¬r+1 ≤ n by omega]

private theorem atZero (r : ℕ) : a r 0 = 0 := by simpa using small r 0 (by omega)

theorem reflect (r : ℕ) (n : ℤ) : a r (-n) = (-1 : ℚ)^(n+1) * a r n := by
  rcases lt_trichotomy n 0 with h|h|h
  · simp only [a, ite_eq_left (show 0 ≤ -n by omega), ite_eq_right (not_le.mpr h)]
    rw [← mul_assoc, ← zpow_add₀ (by norm_num), show n+1+(-n+1) = 2 by omega]
    norm_num
  · simp [h,atZero]
  · simp [a, h.le, not_le.mpr h]

theorem ini (r : ℕ) : Initial r (a r) := by
  have he : a r (r+1) = 1 := by
    rw [← Nat.cast_succ, atNat, G, mul_pow, coeff_mul_X_pow']
    simp [coeff_zero_eq_constantCoeff_apply,constantCoeff_inv]
  refine ⟨?_, he, ?_⟩
  · intro n h k
    rcases le_total 0 n with hn|hn
    · simpa [Int.toNat_of_nonneg hn] using small r n.toNat (by omega)
    · have e : a r (-n) = 0 := by
        simpa [Int.toNat_of_nonneg (show 0 ≤ -n by omega)] using small r (-n).toNat (by omega)
      simpa [e] using reflect r (-n)
  · rw [show -(r:ℤ)-1 = -(r+1:ℤ) by omega, reflect, he, mul_one,
      show (r:ℤ)+1+1 = ((r+2:ℕ):ℤ) by omega, zpow_natCast]

private theorem relation (r : ℕ) :
    G (r+1) - G (r+1)*X - G (r+1)*X*X = G r * X := by
  have h := PowerSeries.inv_mul_cancel (1-X-X^2 : PowerSeries ℚ) (by simp)
  calc
    _ = G (r+1) * (1-X-X^2) := by ring
    _ = G r * X * ((1-X-X^2 : PowerSeries ℚ)⁻¹*(1-X-X^2)) := by
      unfold G
      rw [pow_succ]
      ring
    _ = _ := by rw [h, mul_one]

private def prev (r : ℕ) (n : ℤ) := if r = 0 then 0 else a (r-1) n

private theorem posStep (r : ℕ) (n : ℤ) (hn : 0 ≤ n) :
    D (a r) n = prev r (n+1) := by
  lift n to ℕ using hn
  have h := congrArg (coeff (n+1+1)) (relation r)
  simp only [map_sub, coeff_succ_mul_X] at h
  unfold D prev
  rw [show (n:ℤ)+2 = ((n+1+1 : ℕ):ℤ) by omega, ← Nat.cast_succ, atNat, atNat, atNat,h]
  cases r with
  | zero => simp [G]
  | succ r => simp; rw [← Nat.cast_succ, atNat]

private theorem step (r : ℕ) (n : ℤ) : D (a r) n = prev r (n+1) := by
  by_cases hn : 0 ≤ n
  · exact posStep r n hn
  by_cases e : n = -1
  · subst n
    have h := reflect r 1
    norm_num at h
    norm_num [D,prev,h,atZero]
  let k := -n-2
  have h := posStep r k (by unfold k; omega)
  unfold D at *
  have ep : prev r (-(k+1)) = (-1:ℚ)^(k+1+1) * prev r (k+1) := by
    unfold prev
    split
    · simp
    · rw [reflect]
  rw [show n+2 = -k by unfold k; omega, show n+1 = -(k+1) by unfold k; omega,
      show n = -(k+2) by unfold k; omega, ep, reflect, reflect, reflect, ← h,
      show k+2+1 = k+1+1+1 by omega, zpow_add₀ (by norm_num) (k+1+1) 1,
      zpow_add₀ (by norm_num) (k+1) 1]
  norm_num
  ring

private theorem commute (m : ℕ) (f : ℤ → ℚ) :
    D^[m] (fun n => f (n+1)) = fun n => D^[m] f (n+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    funext n
    simp only [Function.iterate_succ_apply',D]
    rw [show n+2+1 = n+1+2 by omega]

theorem recu (r : ℕ) : D^[r+1] (a r) = 0 := by
  induction r with
  | zero => funext n; simpa [prev] using step 0 n
  | succ r ih =>
    have e : D (a (r+1)) = fun n => a r (n+1) := by
      funext n
      simpa [prev] using step (r+1) n
    rw [Function.iterate_succ_apply, e, commute, ih]
    rfl
end Q408

