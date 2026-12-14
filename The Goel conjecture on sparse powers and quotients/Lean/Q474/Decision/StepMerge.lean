import Q474.Decision.TorsionStep
import Q474.Arithmetic.ListDivision
import OAI.NumberTheory.Transcendence.Eff.Algebraic

namespace Q474.Decision

open Q474.Arithmetic OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

def clearedTerms (L : List (K × Polynomial K)) (d r : ℕ) : List (K × Polynomial K) :=
  reducedTerms (mergeProgression L (torsionStep (Module.finrank ℚ K) d) r)

theorem clearedTerms_eval (L : List (K × Polynomial K)) (d r m : ℕ) (hm : 0 < m) :
    evalTermList (clearedTerms L d r) m =
      evalTermList L (torsionStep (Module.finrank ℚ K) d * m + r) := by
  rw [clearedTerms, reducedTerms_eval _ _ hm, mergeProgression_eval]

theorem clearedTerms_power (L : List (K × Polynomial K)) (d r : ℕ)
    {z : K × Polynomial K} (hz : z ∈ clearedTerms L d r) :
    ∃ x : Kˣ, (x : K) ^ torsionStep (Module.finrank ℚ K) d = z.1 := by
  have hne := (reducedTerms_nonzero _ _ hz).1
  obtain ⟨t, ht, he⟩ := (mergeProgression_root_iff _ 1 0 z.1).mp
    (List.mem_map.mpr ⟨z, (List.mem_filter.mp hz).1, rfl⟩)
  rw [pow_one] at he
  obtain ⟨u, _, hu⟩ := (mergeProgression_root_iff L _ r t.1).mp
    (List.mem_map.mpr ⟨t, ht, rfl⟩)
  by_cases hd : d = 0
  · exact ⟨1, by rw [he, hu, hd]; simp [torsionStep]⟩
  have hn : u.1 ≠ 0 := by
    intro h
    apply hne
    rw [he, hu, h, zero_pow (torsionStep_pos _ (Nat.pos_of_ne_zero hd)).ne']
  exact ⟨Units.mk0 u.1 hn, (he.trans hu).symm⟩

/-- A single torsion-free subgroup contains all nonzero roots of all merged
lists. It is independent of the residue and of the chosen numerator. -/
theorem clearedTerms_group (d : ℕ) :
    IsMulTorsionFree (rootPowerGroup (⊤ : Subgroup Kˣ)
      (torsionStep (Module.finrank ℚ K) d)) ∧
    ∀ (L : List (K × Polynomial K)) (r : ℕ), ∀ z ∈ clearedTerms L d r,
      ∃ x : rootPowerGroup (⊤ : Subgroup Kˣ) (torsionStep (Module.finrank ℚ K) d),
        ((x : Kˣ) : K) = z.1 := by
  refine ⟨rootPowerGroup_torsionFree _ _ (torsionStep_kills d), ?_⟩
  intro L r z hz
  obtain ⟨x, hx⟩ := clearedTerms_power L d r hz
  exact ⟨(rootPowerMap (⊤ : Subgroup Kˣ) _).rangeRestrict ⟨x, trivial⟩, by
    change ((x ^ torsionStep (Module.finrank ℚ K) d : Kˣ) : K) = _
    rw [Units.val_pow_eq_pow_val, hx]⟩

theorem effective_torsionStep :
    Can (INPUT (n d : ℕ), getE (torsionStep n d)) := by
  eff_intro n d
  unfold torsionStep
  eff

theorem effective_nf_step [EnumQbar] :
    Can (ALL K : IntermediateField ℚ ℂ, nfData K ⟶ₑ INPUT d : ℕ,
      getE (torsionStep (Module.finrank ℚ K) d)) := by
  eff_intro K hK d
  have : NumberField K := (can_nfData_iff K).mp hK.can
  eff_obtain a ha := can_nf_primitive K
  · eff
  have h := (Field.primitive_element_iff_minpoly_natDegree_eq ℚ a).mp ha
  rw [← h]
  eff_apply effective_torsionStep (minpoly ℚ a).natDegree d <;> eff

theorem effective_nf_merge [EnumQbar] :
    Can (ALL K : IntermediateField ℚ ℂ, nfData K ⟶ₑ
      INPUT (L : List (K × Polynomial K)) (d r : ℕ),
        getE (reducedTerms (mergeProgression L (torsionStep (Module.finrank ℚ K) d) r))) := by
  let : GQOrbit := GQOrbit.assemblyStep
  eff_intro K hK L d r
  eff_have : getE (torsionStep (Module.finrank ℚ K) d)
  · eff_apply effective_nf_step K d <;> eff
  eff_have : getE (mergeProgression L (torsionStep (Module.finrank ℚ K) d) r)
  · eff_apply effective_mergeProgression K _ _ _ <;> eff
  eff_apply effective_reducedTerms K _ <;> eff

end
end Q474.Decision
