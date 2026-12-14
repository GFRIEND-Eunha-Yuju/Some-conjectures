import Q474.Counter.QuarticRatio
import Q474.Counter.QuarticResolvent
import Mathlib.FieldTheory.Galois.Basic

/-! Nondegeneracy of the quartic via the cubic resolvent. -/

namespace Q474.Counter

variable {K : Type*} [Field K]

private theorem quartic_pair_or_complement {a b c d x y : K} (φ : K →+* ℂ)
    (hab : φ b = star (φ a)) (hxy : φ y = star (φ x)) (hne : x ≠ y)
    (hx : x = a ∨ x = b ∨ x = c ∨ x = d)
    (hy : y = a ∨ y = b ∨ y = c ∨ y = d) :
    x * y = a * b ∨ x * y = c * d := by
  have hba : φ a = star (φ b) := by rw [hab, star_star]
  have hyx : φ x = star (φ y) := by rw [hxy, star_star]
  by_cases hxa : x = a
  · have hyb : y = b := φ.injective (by rw [hxy, hxa, hab])
    exact Or.inl (by rw [hxa, hyb])
  by_cases hxb : x = b
  · have hya : y = a := φ.injective (by rw [hxy, hxb, hba])
    exact Or.inl (by rw [hxb, hya, mul_comm])
  have hya : y ≠ a := fun h => hxb (φ.injective (by rw [hyx, h, hab]))
  have hyb : y ≠ b := fun h => hxa (φ.injective (by rw [hyx, h, hba]))
  right
  rcases (hx.resolve_left hxa).resolve_left hxb with h | h <;>
    rcases (hy.resolve_left hya).resolve_left hyb with k | k
  · exact (hne (h.trans k.symm)).elim
  · rw [h, k]
  · rw [h, k, mul_comm]
  · exact (hne (h.trans k.symm)).elim

variable [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K]

theorem quartic_nontorsion_pair (φ : K →+* ℂ) (a b : Kˣ) (c d : K)
    (hne : a ≠ b)
    (factor : ∀ x : K, (x - (a : K)) * (x - (b : K)) * (x - c) * (x - d) = x ^ 4 + x + 1) :
    ¬ IsOfFinOrder (a / b) := by
  intro hfin
  have ha : (a : K) ^ 4 + (a : K) + 1 = 0 := by simpa using (factor (a : K)).symm
  have hb : (b : K) ^ 4 + (b : K) + 1 = 0 := by simpa using (factor (b : K)).symm
  have hab := quartic_ratio_conj ha hb hne hfin φ
  have hprod : ((a : K) * (b : K)) * (c * d) = 1 := by
    simpa [mul_assoc] using factor 0
  have fixed : ∀ σ : K ≃ₐ[ℚ] K, σ ((a : K) * (b : K) + c * d) =
      (a : K) * (b : K) + c * d := by
    intro σ
    have roots (x : K) (hx : x ^ 4 + x + 1 = 0) :
        σ x = (a : K) ∨ σ x = (b : K) ∨ σ x = c ∨ σ x = d := by
      have h := congrArg σ hx
      rw [map_add, map_add, map_pow, map_one, map_zero, ← factor] at h
      simpa only [mul_eq_zero, sub_eq_zero, or_assoc] using h
    have hxy : φ (σ (b : K)) = star (φ (σ (a : K))) :=
      quartic_ratio_conj ha hb hne hfin (φ.comp σ.toRingEquiv.toRingHom)
    have hne' : σ (a : K) ≠ σ (b : K) :=
      fun h => hne (Units.ext (σ.injective h))
    have hpair := quartic_pair_or_complement φ hab hxy hne' (roots _ ha) (roots _ hb)
    have hσ := congrArg σ hprod
    rw [map_mul, map_mul, map_one] at hσ
    rw [map_add, map_mul]
    rcases hpair with h | h
    · rw [h] at hσ ⊢
      have hcd := mul_left_cancel₀ (mul_ne_zero a.ne_zero b.ne_zero) (hσ.trans hprod.symm)
      rw [hcd]
    · rw [h] at hσ ⊢
      have hnecd : c * d ≠ 0 := fun hzero => by
        rw [hzero, mul_zero] at hprod
        exact zero_ne_one hprod
      have he := mul_left_cancel₀ hnecd
        (hσ.trans ((mul_comm (c * d) ((a : K) * (b : K))).trans hprod).symm)
      rw [he, add_comm]
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp
    ((IsGalois.mem_bot_iff_fixed (F := ℚ) ((a : K) * (b : K) + c * d)).mpr fixed)
  have hres := quartic_resolvent (a : K) (b : K) c d factor
  apply quartic_resolvent_no_rat_root q
  apply (algebraMap ℚ K).injective
  rw [map_sub, map_sub, map_pow, map_mul, map_ofNat, map_one, map_zero, hq]
  exact hres

end Q474.Counter
