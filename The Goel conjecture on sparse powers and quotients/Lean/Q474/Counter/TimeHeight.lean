import Q474.EffectiveGap
import Q474.Geometry.OrbitCharacter

/-! Removing the time coordinate of a Laurent support changes the projective
height by at most an explicit multiple of the logarithm of the index. -/

open AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith
open scoped Classical

namespace Q474.Counter
variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι]

theorem diagonal_height_le (x y : ι → K) :
    projectiveHeight (fun i => x i * y i) ≤ projectiveHeight x + projectiveHeight y := by
  by_cases hx : x = 0
  · subst x
    simpa [projectiveHeight_const] using projectiveHeight_nonneg y
  by_cases hy : y = 0
  · subst y
    simpa [projectiveHeight_const] using projectiveHeight_nonneg x
  refine (projectiveHeight_mono
    (Set.finite_range (fun i : ι × ι => x i.1 * y i.2)) ?_).trans_eq ?_
  · rintro _ ⟨i,rfl⟩
    exact ⟨(i,i),rfl⟩
  · rw [projectiveHeight_eq (Set.finite_range _), projectiveHeight_eq (Set.finite_range _),
      projectiveHeight_eq (Set.finite_range _), Height.logHeight_fun_mul_eq hx hy, add_div]

theorem time_tuple_height (d : ι → ℤ) (m : ℕ) (hm : 0 < m) :
    projectiveHeight (fun i => (m : K) ^ d i) ≤
      (∑ i, ((d i).natAbs : ℝ)) * Real.log m := by
  refine (projectiveHeight_le_affineHeight _).trans ((affineHeight_le_sum _).trans_eq ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases d i with
  | ofNat a => simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast,
      height_pow, time_height m hm]
  | negSucc a => simp only [zpow_negSucc, height_inv, height_pow, time_height m hm,
      Int.natAbs_negSucc]

theorem remove_time_height (d : ι → ℤ) (x : ι → K) (m : ℕ) (hm : 0 < m) :
    |projectiveHeight (fun i => (m : K) ^ d i * x i ^ m) -
      (m : ℝ) * projectiveHeight x| ≤ (∑ i, ((d i).natAbs : ℝ)) * Real.log m := by
  have hp : projectiveHeight (fun i => x i ^ m) = (m : ℝ) * projectiveHeight x := by
    rw [projectiveHeight_eq (Set.finite_range _), projectiveHeight_eq (Set.finite_range _)]
    change Height.logHeight (x ^ m) / _ = _
    rw [Height.logHeight_pow, mul_div_assoc]
  rw [← hp, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    exact (diagonal_height_le _ _).trans
      (add_le_add (time_tuple_height (K := K) d m hm) le_rfl)
  · have h := diagonal_height_le (fun i => (m : K) ^ (-d i))
      (fun i => (m : K) ^ d i * x i ^ m)
    have hn : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp only [zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero _ hn)] at h
    have ht := time_tuple_height (K := K) (fun i => -d i) m hm
    simp only [Int.natAbs_neg, zpow_neg] at ht
    exact sub_le_iff_le_add.mpr (h.trans (add_le_add ht le_rfl))

section OnTorus
variable {k α : Type} [Field k] [NumberField k] [Fintype α] {W : Scheme.{0}}

theorem orbit_monomial (f : Option α → W.Rawˣ)
    (g : α → k) (m : ℕ) (hm : 0 < m) (z : W.pt k)
    (ht : z.eval (f none).val = m)
    (hg : ∀ i, z.eval (f (some i)).val = g i ^ m) (w : Option α → ℤ) :
    z.eval (Geometry.sectionCharacter f w).val =
      (m : k) ^ w none * (∏ i, g i ^ w (some i)) ^ m := by
  have hn : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Geometry.orbit_character_value f g w m hm z ht hg,
    ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hn]
  congr 2
  omega

theorem orbit_support_height (f : Option α → W.Rawˣ)
    (g : α → k) (m : ℕ) (hm : 0 < m) (z : W.pt k)
    (ht : z.eval (f none).val = m)
    (hg : ∀ i, z.eval (f (some i)).val = g i ^ m) (S : Finset (Option α → ℤ)) :
    |projectiveHeight (fun i : ↥S => z.eval (Geometry.sectionCharacter f i.val).val) -
      (m : ℝ) * projectiveHeight (fun i : ↥S => ∏ j, g j ^ i.val (some j))| ≤
        (∑ i : ↥S, ((i.val none).natAbs : ℝ)) * Real.log m := by
  simp only [orbit_monomial f g m hm z ht hg]
  exact remove_time_height (fun i : ↥S => i.val none)
    (fun i : ↥S => ∏ j, g j ^ i.val (some j)) m hm

theorem projected_support_height (g : α → k) (S : Finset (Option α → ℤ)) :
    projectiveHeight (fun i : ↥S => ∏ j, g j ^ i.val (some j)) =
      projectiveHeight (fun i : ↥(S.image (fun w => w ∘ some)) => ∏ j, g j ^ i.val j) := by
  apply projectiveHeight_congr
  ext x
  constructor
  · rintro ⟨⟨w,hw⟩,rfl⟩
    exact ⟨⟨w ∘ some, Finset.mem_image.mpr ⟨w,hw,rfl⟩⟩,rfl⟩
  · rintro ⟨⟨w,hw⟩,rfl⟩
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨⟨u,hu⟩,rfl⟩

end OnTorus
end Q474.Counter
