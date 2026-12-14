import Q475.LatticeHeight

namespace Q475

private theorem norm_of_finite_height_balls {r : ℕ} (h : (Fin r → ℤ) → ℝ)
    (hadd : ∀ x y, h (x + y) ≤ h x + h y)
    (hsmul : ∀ (k : ℤ) x, h (k • x) = ‖k‖ * h x)
    (hfinite : ∀ R : ℝ, {x | h x ≤ R}.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖z‖ ≤ C * (h z + 2) := by
  obtain ⟨H, hH⟩ := (Set.finite_range (fun i : Fin r => h (Pi.single i 1))).bddAbove
  have upper := lattice_height_bound h hadd hsmul (le_max_right H 0)
    (fun i => (hH (Set.mem_range_self i)).trans (le_max_left H 0))
  obtain ⟨B, hB⟩ := ((hfinite (1 + (r : ℝ) * max H 0)).image (fun q => ‖q‖)).bddAbove
  have hC : 0 ≤ max B 0 + 1 := by positivity
  refine ⟨max B 0 + 1, hC, fun z => ?_⟩
  have hneg (x) : h (-x) = h x := by simpa using hsmul (-1) x
  have hz : 0 ≤ h z := by
    have hzero : h 0 = 0 := by simpa using hsmul 0 0
    have hh := hadd z (-z)
    rw [add_neg_cancel, hzero, hneg] at hh
    linarith
  let m : ℤ := ⌊h z⌋ + 1
  have hlow : h z < (m : ℝ) := by simp [m]
  have hhigh : (m : ℝ) ≤ h z + 2 := by
    simp only [m, Int.cast_add, Int.cast_one]
    linarith [Int.floor_le (h z)]
  have hm : 0 < (m : ℝ) := hz.trans_lt hlow
  have hm' : 0 < m := by exact_mod_cast hm
  have hmn : ‖m‖ = (m : ℝ) := by rw [Int.norm_eq_abs, abs_of_pos hm]
  let q := fun i => z i / m
  let t := fun i => z i % m
  have he : t + m • q = z := by
    ext i
    exact Int.emod_add_mul_ediv (z i) m
  have ht : ‖t‖ ≤ (m : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg hm.le).2 fun i => ?_
    have ht0 : 0 ≤ (t i : ℝ) := by exact_mod_cast Int.emod_nonneg (z i) hm'.ne'
    rw [Int.norm_eq_abs, abs_of_nonneg ht0]
    exact_mod_cast (Int.emod_lt_of_pos (z i) hm').le
  have hq : h q ≤ 1 + (r : ℝ) * max H 0 := by
    apply le_of_mul_le_mul_left _ hm
    have hsum := hadd z (-t)
    rw [show z + -t = m • q by rw [← he]; abel, hsmul, hmn, hneg] at hsum
    calc
      _ ≤ h z + h t := hsum
      _ ≤ (m : ℝ) + (r : ℝ) * max H 0 * m :=
        add_le_add hlow.le ((upper t).trans (mul_le_mul_of_nonneg_left ht (by positivity)))
      _ = _ := by ring
  have hbq : ‖q‖ ≤ max B 0 := le_trans (hB ⟨q, hq, rfl⟩) (le_max_left B 0)
  calc
    ‖z‖ = ‖t + m • q‖ := congrArg norm he.symm
    _ ≤ ‖t‖ + ‖m • q‖ := norm_add_le _ _
    _ ≤ (m : ℝ) + (m : ℝ) * max B 0 := by
      refine add_le_add ht ((norm_zsmul_le m q).trans ?_)
      rw [hmn]
      exact mul_le_mul_of_nonneg_left hbq hm.le
    _ = (max B 0 + 1) * m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hhigh hC

/-- Euclidean division by the integer just above the height puts the
quotient vector in a fixed Northcott set. -/
theorem exponent_norm_height {K : Type} [Field K] [NumberField K] {r : ℕ}
    (α : Fin r → K) (ha : ∀ i, α i ≠ 0)
    (hi : ∀ z : Fin r → ℤ, (∏ t, α t ^ z t) = 1 → ∀ t, z t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin r → ℤ,
      ‖z‖ ≤ C * (Height.logHeight₁ (∏ t, α t ^ z t) + 2) := by
  let χ : (Fin r → ℤ) →+ Additive Kˣ :=
    { toFun := fun z => Additive.ofMul (∏ i, (Units.mk0 (α i) (ha i)) ^ z i)
      map_zero' := by simp
      map_add' := by
        intro v w
        simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
        rfl }
  let f (z : Fin r → ℤ) : K := (χ z).toMul
  have hf (z) : f z = ∏ i, α i ^ z i := by
    simp [f, χ, Units.val_zpow_eq_zpow_val]
  have hinj : Function.Injective f := by
    intro x y e
    have e' : χ x = χ y := congrArg Additive.ofMul (Units.ext e)
    have hx : f (x - y) = 1 := by simp [f, map_sub, e']
    rw [hf] at hx
    exact sub_eq_zero.mp (funext (hi _ hx))
  simp_rw [← hf]
  apply norm_of_finite_height_balls (fun z => Height.logHeight₁ (f z))
  · intro x y
    unfold f
    rw [map_add]
    exact Height.logHeight₁_mul_le _ _
  · intro k x
    unfold f
    rw [map_zsmul]
    change Height.logHeight₁ (((χ x).toMul ^ k : Kˣ) : K) = _
    simp only [Units.val_zpow_eq_zpow_val, Height.logHeight₁_zpow, Int.norm_eq_abs]
    simp
  · intro R
    exact (NumberField.finite_setOfPred_logHeight₁_le K R).preimage hinj.injOn

end Q475
