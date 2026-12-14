import Q475.DenominatorBase
import Q475.DenominatorStabilizer

namespace Q475

/-- For a pivot with nonzero coefficient, clear the denominator of each
coefficient ratio separately. Deleting the pivot column leaves a diagonal
matrix with nonzero diagonal. -/
private theorem dual_integer_rows {m : ℕ} (φ : Module.Dual ℚ (Fin (m + 1) → ℚ))
    (i : Fin (m + 1)) (hi : φ (Pi.single i 1) ≠ 0) :
    ∃ A : Fin m → Fin (m + 1) → ℤ, LinearIndependent ℤ A ∧
      ∀ a, φ (fun j => (A a j : ℚ)) = 0 := by
  let q (a : Fin m) := φ (Pi.single (i.succAbove a) 1) / φ (Pi.single i 1)
  let A (a : Fin m) : Fin (m + 1) → ℤ :=
    Pi.single (i.succAbove a) ((q a).den : ℤ) - Pi.single i (q a).num
  refine ⟨A, Fintype.linearIndependent_iff.mpr ?_, ?_⟩
  · intro c hc a
    have ha := congrFun hc (i.succAbove a)
    rw [Finset.sum_apply, Finset.sum_eq_single a] at ha
    · have hd : ((q a).den : ℤ) ≠ 0 := by exact_mod_cast (q a).den_ne_zero
      simp only [Pi.smul_apply, smul_eq_mul, A, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (i.succAbove_ne a), sub_zero, Pi.zero_apply] at ha
      exact (mul_eq_zero.mp ha).resolve_right hd
    · intro b _ hba
      have hab : i.succAbove a ≠ i.succAbove b :=
        fun h => hba (Fin.succAbove_right_injective h.symm)
      simp [A, hab, i.succAbove_ne a]
    · simp
  · intro a
    have hrow : (fun j => (A a j : ℚ)) =
        ((q a).den : ℚ) • (Pi.single (i.succAbove a) 1 : Fin (m + 1) → ℚ) -
        ((q a).num : ℚ) • (Pi.single i 1 : Fin (m + 1) → ℚ) := by
      funext j
      simp [A, Pi.single_apply, mul_ite]
    have hd : ((q a).den : ℚ) ≠ 0 := by exact_mod_cast (q a).den_ne_zero
    have hnum : ((q a).num : ℚ) = q a * ((q a).den : ℚ) :=
      (div_eq_iff hd).mp (q a).num_div_den
    have hq : q a * φ (Pi.single i 1) = φ (Pi.single (i.succAbove a) 1) :=
      div_mul_cancel₀ _ hi
    rw [hrow, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hnum,
      mul_comm (q a), mul_assoc, hq, sub_self]

/-- A proper span of block differences yields a real family of pure stabilizers
on which an independent family of n - 1 characters is trivial. -/
theorem stabilizer_rows {n : ℕ} (hn : 0 < n) (V : Set (Point n))
    (B : Finset (ExpBlock n)) (hproper : Submodule.span ℚ (blockDifferences B) ≠ ⊤)
    (hst : ∀ z : Fin n → ℂ, (∀ i, z i ≠ 0) →
      (∀ b ∈ B, ∀ u ∈ b.support, ∀ w ∈ b.support, character u z = character w z) →
      z ∈ pureStabilizer V) :
    ∃ (A : Fin (n - 1) → Fin n → ℤ) (z : ℝ → Fin n → ℂ) (i : Fin n),
      LinearIndependent ℤ A ∧ Function.Injective (fun s => z s i) ∧
      (∀ s, z s ∈ pureStabilizer V) ∧ (∀ s a, character (A a) (z s) = 1) := by
  obtain _ | m := n
  · exact absurd hn (lt_irrefl _)
  obtain ⟨φ, hne, hmap⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top hproper.lt_top inferInstance
  obtain ⟨i, hi⟩ : ∃ i, φ (Pi.single i 1) ≠ 0 := by
    by_contra! h
    apply hne
    apply LinearMap.ext
    intro v
    rw [dual_coordinate_sum φ v]
    simp [h]
  obtain ⟨A, hA, hker⟩ := dual_integer_rows φ i hi
  let z : ℝ → Fin (m + 1) → ℂ := fun s j =>
    Complex.exp ((s * (φ (Pi.single j 1) : ℝ) : ℝ) : ℂ)
  refine ⟨A, z, i, hA, ?_, ?_, ?_⟩
  · intro s t h
    have hreal : (φ (Pi.single i 1) : ℝ) ≠ 0 := by exact_mod_cast hi
    dsimp only [z] at h
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.ofReal_inj,
      Real.exp_eq_exp] at h
    exact mul_right_cancel₀ hreal h
  · intro s
    apply hst (z s) (fun _ => Complex.exp_ne_zero _)
    intro b hb u hu w hw
    have heq : φ (fun j => (u j : ℚ)) = φ (fun j => (w j : ℚ)) := by
      rw [← sub_eq_zero, ← map_sub, ← Submodule.mem_bot ℚ, ← hmap, Submodule.mem_map]
      refine ⟨_, Submodule.subset_span ?_, rfl⟩
      refine ⟨b, hb, u, hu, w, hw, ?_⟩
      funext j
      simp only [Pi.sub_apply, Int.cast_sub]
    dsimp only [z]
    rw [character_dual_exp, character_dual_exp, heq]
  · intro s a
    dsimp only [z]
    rw [character_dual_exp, hker]
    simp

end Q475
