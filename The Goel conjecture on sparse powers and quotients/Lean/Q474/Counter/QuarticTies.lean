import Q474.Counter.QuarticApplication

namespace Q474.Counter
open Polynomial NumberField

variable {K : Type*} [Field K] [NumberField K]
  [IsSplittingField ℚ K (X ^ 4 + X + 1 : ℚ[X])]

theorem quartic_full_factorization (K : Type*) [Field K] [NumberField K]
    [IsSplittingField ℚ K (X ^ 4 + X + 1 : ℚ[X])] :
    ∃ a b c d : K, a ≠ b ∧
      ∀ x : K, (x - a) * (x - b) * (x - c) * (x - d) = x ^ 4 + x + 1 := by
  have hcard := splitting_rootSet_card (K := K) quartic_irreducible
  have hone : 1 < Fintype.card ((X ^ 4 + X + 1 : ℚ[X]).rootSet K) :=
    hcard.symm ▸ quartic_degree_gt_one
  letI : Nontrivial ((X ^ 4 + X + 1 : ℚ[X]).rootSet K) :=
    Fintype.one_lt_card_iff_nontrivial.mp hone
  obtain ⟨a, b, hab⟩ := exists_pair_ne ((X ^ 4 + X + 1 : ℚ[X]).rootSet K)
  have hroot (i : (X ^ 4 + X + 1 : ℚ[X]).rootSet K) : i.val ^ 4 + i.val + 1 = 0 := by
    simpa [IsRoot.def] using
      splittingRootUnit_isRoot quartic_irreducible quartic_degree_gt_one i
  have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
  obtain ⟨c, d, hd⟩ := quartic_complete (IsSplittingField.splits K _)
    (hroot a) (hroot b) hne
  exact ⟨a.val, b.val, c, d, hne, hd⟩

theorem quartic_infinite_place_tie (σ : K →+* ℂ) (x : K) (hx : x ^ 4 + x + 1 = 0) :
    ∃ y : K, y ^ 4 + y + 1 = 0 ∧ y ≠ x ∧ ‖σ y‖ = ‖σ x‖ := by
  obtain ⟨a, b, c, d, _, hf⟩ := quartic_full_factorization K
  exact quartic_archimedean_tie a b c d hf quartic_real_ne_zero σ hx

theorem quartic_finite_place_tie (v : AbsoluteValue K ℝ)
    (hv : ∀ a b, v (a + b) ≤ max (v a) (v b)) (x : K) (hx : x ^ 4 + x + 1 = 0) :
    ∃ y : K, y ^ 4 + y + 1 = 0 ∧ y ≠ x ∧ v y = v x := by
  obtain ⟨a, b, c, d, hab, hf⟩ := quartic_full_factorization K
  have ha : a ^ 4 + a + 1 = 0 := by simpa using (hf a).symm
  have hb : b ^ 4 + b + 1 = 0 := by simpa using (hf b).symm
  by_cases h : a = x
  · exact ⟨b, hb, fun he => hab (h.trans he.symm),
      (quartic_finite_modulus v hv hb).trans (quartic_finite_modulus v hv hx).symm⟩
  · exact ⟨a, ha, h,
      (quartic_finite_modulus v hv ha).trans (quartic_finite_modulus v hv hx).symm⟩

end Q474.Counter
