import Q475.DenominatorBase

namespace Q475

theorem dual_coordinate_sum {n : ℕ} (φ : Module.Dual ℚ (Fin n → ℚ))
    (v : Fin n → ℚ) :
    φ v = ∑ i, v i * φ (Pi.single i 1) := by
  have expand : (∑ i, v i • (Pi.single i 1 : Fin n → ℚ)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    φ v = φ (∑ i, v i • (Pi.single i 1 : Fin n → ℚ)) := congrArg φ expand.symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

/-- A rational functional evaluated on a character gives its logarithm along
the associated real one-parameter subgroup. -/
theorem character_dual_exp {n : ℕ} (φ : Module.Dual ℚ (Fin n → ℚ))
    (s : ℝ) (u : Fin n → ℤ) :
    character u (fun i => Complex.exp ((s * (φ (Pi.single i 1) : ℝ) : ℝ) : ℂ)) =
      Complex.exp ((s * (φ (fun i => (u i : ℚ)) : ℝ) : ℝ) : ℂ) := by
  rw [dual_coordinate_sum φ]
  simp only [character, ← Complex.exp_int_mul, ← Complex.exp_sum]
  apply congrArg Complex.exp
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Finite pure stabilizer forces the within-block differences to span
the full rational character space. -/
theorem denominator_span {n : ℕ} (V : Set (Point n)) (B : Finset (ExpBlock n))
    (hfin : (pureStabilizer V).Finite)
    (hst : ∀ z : Fin n → ℂ, (∀ i, z i ≠ 0) →
      (∀ b ∈ B, ∀ u ∈ b.support, ∀ w ∈ b.support, character u z = character w z) →
      z ∈ pureStabilizer V) :
    Submodule.span ℚ (blockDifferences B) = ⊤ := by
  apply top_unique
  intro x _
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  let z : ℝ → Fin n → ℂ := fun s i =>
    Complex.exp ((s * (φ (Pi.single i 1) : ℝ) : ℝ) : ℂ)
  have hz (s : ℝ) : z s ∈ pureStabilizer V := by
    apply hst (z s) (fun _ => Complex.exp_ne_zero _)
    intro b hb u hu w hw
    have heq : φ (fun i => (u i : ℚ)) = φ (fun i => (w i : ℚ)) := by
      rw [← sub_eq_zero, ← map_sub]
      apply hφ
      apply Submodule.subset_span
      refine ⟨b, hb, u, hu, w, hw, ?_⟩
      funext i
      simp only [Pi.sub_apply, Int.cast_sub]
    dsimp only [z]
    rw [character_dual_exp, character_dual_exp, heq]
  rw [dual_coordinate_sum φ x]
  apply Finset.sum_eq_zero
  intro i _
  suffices φ (Pi.single i 1) = 0 by rw [this, mul_zero]
  by_contra hne
  have hreal : (φ (Pi.single i 1) : ℝ) ≠ 0 := by exact_mod_cast hne
  have hinj : Function.Injective z := by
    intro s t h
    have hi := congrFun h i
    dsimp only [z] at hi
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.ofReal_inj,
      Real.exp_eq_exp] at hi
    exact mul_right_cancel₀ hreal hi
  exact Set.infinite_of_injective_forall_mem hinj hz hfin

end Q475
