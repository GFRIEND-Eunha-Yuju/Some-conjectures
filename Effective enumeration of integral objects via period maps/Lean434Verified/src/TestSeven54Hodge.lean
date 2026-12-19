import TestSeven53Siegel

/-! # The actual polarized weight-one domain of the §7 matrices
The tensor identification, alternating form and conjugation below are those of
`LegendreProduct`.  We retain the entire integer-indexed filtration. -/
noncomputable section
namespace Q478.TheoremSeven.Seven54
open Module Q478.Twelve.LegendreProduct Q478.Twelve.PolarizedFrames
open PolarizedOrbit Positive.Active.PeriodDomainInput Positive.PathGeneration.FlagIsometry
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 6500

variable {n : ℕ}

def weightOne (n : ℕ) : Data (RealSpace n) where
  weight := 1
  Q := realForm n
  parity u v := by
    rw [zpow_one, neg_one_mul]
    exact (LinearMap.IsAlt.neg (blockForm_alt ℝ n) u v).symm
  nondeg := (blockForm_nondegenerate ℝ n).2
  lo := 0
  hi := 1
  le := by decide
  hodge p := if p = 1 ∨ p = 0 then n else 0

theorem integral_isometric (n : ℕ) : integralSp n ≤ realIsometries (weightOne n).Q :=
  integral_le_real n

theorem scalar_form (v w : Space n) :
    (weightOne n).qC (complexify n) v w = complexForm n v w := by
  change (realForm n).baseChange ℂ ((complexify n).symm v) ((complexify n).symm w) = _
  rw [← complexify_form, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem scalar_conj (v : Space n) : sigma (complexify n) v = realStructure v := by
  obtain ⟨x, rfl⟩ := (complexify n).surjective v
  change complexify n (Q478.Twelve.PolarizedFrames.bar _ ((complexify n).symm _)) = _
  rw [LinearEquiv.symm_apply_apply]
  induction x using TensorProduct.inductionOn with
  | tmul a u => rw [bar_tmul, complexify_conj]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    funext i
    simp [realStructure, Q478.Twelve.WeightOne.bar]

private theorem bar_top : Data.barStep (complexify n) ⊤ = ⊤ :=
  top_unique fun _ _ ↦ Submodule.mem_top

private theorem bar_bot : Data.barStep (complexify n) ⊥ = ⊥ := by
  apply bot_unique
  intro v hv
  change sigma (complexify n) v ∈ (⊥ : Submodule ℂ (Space n)) at hv
  rw [Submodule.mem_bot] at hv ⊢
  rw [← sigma_sigma (complexify n) v, hv, map_zero]

private theorem conjugate_step (F : PeriodDomain n) :
    Data.barStep (complexify n) (F.val 1) = F.property.opposed.choose := by
  ext v
  change sigma (complexify n) v ∈ F.val 1 ↔ _
  have h := F.property.opposed.choose_spec.2.2 (sigma (complexify n) v)
  rw [← scalar_conj, sigma_sigma] at h
  exact h.symm

private theorem piece_eq (F : PeriodDomain n) (p : ℤ) :
    (weightOne n).piece (complexify n) F.val p = (grading F).piece p := by
  change F.val p ⊓ Data.barStep (complexify n) (F.val (1 - p)) =
    if p = 1 then F.val 1 else if p = 0 then F.property.opposed.choose else ⊥
  by_cases h : p = 1
  · subst p
    rw [sub_self, F.property.exhaustive 0 le_rfl, bar_top, inf_top_eq, ite_eq_left rfl]
  by_cases k : p = 0
  · subst p
    rw [sub_zero, F.property.exhaustive 0 le_rfl, top_inf_eq, conjugate_step, ite_eq_right h, ite_eq_left rfl]
  rw [ite_eq_right h, ite_eq_right k]
  by_cases hp : 1 < p
  · rw [F.property.separated p hp, bot_inf_eq]
  rw [F.property.separated (1-p) (by omega), bar_bot, inf_bot_eq]

private theorem positive_first (F : PeriodDomain n) (v : Space n) (hv : v ∈ F.val 1) (hn : v ≠ 0) :
    0 < (Complex.I * (weightOne n).qC (complexify n) v (sigma (complexify n) v)).re := by
  obtain ⟨r, hr, he⟩ := F.property.positive v hv hn
  rw [scalar_form, scalar_conj, he, Complex.ofReal_re]
  exact hr

/-- Both opposite degrees, including the conjugate degree's Weil sign, and
all vanishing Hodge numbers are proved for every full-domain flag. -/
theorem weightOne_pure (F : PeriodDomain n) : (weightOne n).Pure (complexify n) F.val := by
  refine ⟨F.property.decreasing, F.property.exhaustive 0 le_rfl,
    F.property.separated 2 (by decide), ?_, ?_, ?_, ?_⟩
  · intro p
    change F.val p ⊔ Data.barStep (complexify n) (F.val (1 + 1 - p)) = ⊤
    by_cases h : p ≤ 0
    · rw [F.property.exhaustive p h, top_sup_eq]
    by_cases k : p = 1
    · subst p
      rw [add_sub_cancel_right, conjugate_step]
      exact F.property.opposed.choose_spec.1.codisjoint.eq_top
    rw [F.property.exhaustive (1 + 1 - p) (by omega), bar_top, sup_top_eq]
  · intro p u v hu hv
    change v ∈ F.val (1 + 1 - p) at hv
    rw [scalar_form]
    by_cases h : 1 < p
    · rw [F.property.separated p h, Submodule.mem_bot] at hu
      rw [hu, map_zero, LinearMap.zero_apply]
    by_cases k : p = 1
    · subst p
      rw [add_sub_cancel_right] at hv
      exact F.property.isotropic u hu v hv
    rw [F.property.separated (1 + 1 - p) (by omega), Submodule.mem_bot] at hv
    rw [hv, map_zero]
  · intro p v hv hn
    change 0 < (Complex.I ^ (2*p - (1 : ℤ)) *
      (weightOne n).qC (complexify n) v (sigma (complexify n) v)).re
    by_cases h : p = 1
    · subst p
      rw [show (2 * 1 - 1 : ℤ) = 1 by decide, zpow_one]
      exact positive_first F v hv.1 hn
    by_cases k : p = 0
    · subst p
      have hm : sigma (complexify n) v ∈ F.val 1 := hv.2
      have hz : sigma (complexify n) v ≠ 0 := fun he ↦ hn (by
        rw [← sigma_sigma (complexify n) v, he, map_zero])
      have hp := positive_first F _ hm hz
      rw [sigma_sigma, Data.qC_parity] at hp
      change 0 < (Complex.I * ((-1 : ℂ) ^ (1 : ℤ) * _)).re at hp
      rw [show (2 * 0 - 1 : ℤ) = -1 by decide, zpow_neg_one, Complex.inv_I]
      simpa only [zpow_one, neg_one_mul, mul_neg, neg_mul, one_mul] using hp
    rw [piece_eq] at hv
    simp [grading, h, k] at hv
    exact (hn hv).elim
  · intro p
    rw [piece_eq]
    change finrank ℂ (↥(if p = 1 then F.val 1 else if p = 0 then F.property.opposed.choose else
      (⊥ : Submodule ℂ (Space n)))) = if p = 1 ∨ p = 0 then n else 0
    by_cases h : p = 1
    · subst p; exact F.property.rank
    by_cases k : p = 0
    · subst p; exact F.property.opposed.choose_spec.2.1
    simp [h, k]

abbrev PureDomain (n : ℕ) := (weightOne n).Domain (complexify n)

def toPure (F : PeriodDomain n) : PureDomain n :=
  (weightOne n).point (complexify n) F.val (weightOne_pure F)

theorem toPure_injective : Function.Injective (toPure (n := n)) :=
  fun _ _ e ↦ Subtype.ext (congrArg (fun x : PureDomain n ↦ x.val.fil) e)

end Q478.TheoremSeven.Seven54
end
