import Q475.WronskianRank

open Filter

namespace Q475

/-- Bounded integral orders on a spanning family of differences determine
one order vector on a set belonging to the ultrafilter. -/
theorem eventually_orders_constant {ι : Type*} {n : ℕ} (U : Ultrafilter ι)
    (B : Finset (ExpBlock n)) (hspan : Submodule.span ℚ (blockDifferences B) = ⊤)
    (z : ι → Fin n → ℤ)
    (hbound : ∀ b ∈ B, ∀ u ∈ b.support, ∀ w ∈ b.support, ∃ C : ℤ,
      ∀ᶠ a in (U : Filter ι), |∑ i, (u i - w i) * z a i| ≤ C) :
    ∃ v : Fin n → ℤ, ∀ᶠ a in (U : Filter ι), z a = v := by
  have hpairs : ∀ᶠ a₀ in (U : Filter ι), ∀ᶠ a in (U : Filter ι),
      ∀ b ∈ B, ∀ u ∈ b.support, ∀ w ∈ b.support,
        (∑ i, (u i - w i) * z a i) = ∑ i, (u i - w i) * z a₀ i := by
    simp only [eventually_all_finset]
    intro b hb u hu w hw
    obtain ⟨C, hC⟩ := hbound b hb u hu w hw
    have hmem : ∀ᶠ a in (U : Filter ι), ∃ t ∈ Set.Icc (-C) C,
        (∑ i, (u i - w i) * z a i) = t :=
      hC.mono fun _ ha => ⟨_, abs_le.mp ha, rfl⟩
    obtain ⟨t, _, ht⟩ := (Ultrafilter.eventually_exists_mem_iff
      (f := U) (P := fun t a => (∑ i, (u i - w i) * z a i) = t)
      (Set.finite_Icc (-C) C)).mp hmem
    exact ht.mono fun _ ha₀ => ht.mono fun _ ha => ha.trans ha₀.symm
  obtain ⟨a₀, ha₀⟩ := hpairs.exists
  refine ⟨z a₀, ha₀.mono fun a ha => sub_eq_zero.mp ?_⟩
  apply blockDifferences_zero B hspan
  intro b hb u hu w hw
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ha b hb u hu w hw, sub_self]

end Q475
