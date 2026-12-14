import Q475.DenominatorBase

namespace Q475

/-- Passing to the intermediate field preserves the vanishing sum and every
nonvanishing proper subsum, with indices restricted to the support. -/
theorem lift_block {n : ℕ} (F : IntermediateField (algebraicClosure ℚ ℂ) ℂ)
    (V : Submodule (algebraicClosure ℚ ℂ) F) (b : ExpBlock n) (x : Fin n → ℂ)
    (hmin : b.Minimal (graph x))
    (ha : ∀ u ∈ b.support, ∃ z ∈ V, (z : ℂ) = MvPolynomial.eval x (b.coeff u))
    (y : Fin n → F) (hy : ∀ i, (y i : ℂ) = Complex.exp (x i)) :
    ∃ a : ↥b.support → F, (∀ u, a u ≠ 0) ∧ (∀ u, a u ∈ V) ∧
      (∑ u : ↥b.support, a u * (∏ i, y i ^ u.val i)) = 0 ∧
      ∀ s : Finset ↥b.support, s.Nonempty → s ≠ Finset.univ →
        ∑ u ∈ s, a u * (∏ i, y i ^ u.val i) ≠ 0 := by
  classical
  choose a haV hcoe using fun u : ↥b.support => ha u.val u.property
  have hterm (u : ↥b.support) :
      algebraMap F ℂ (a u * (∏ i, y i ^ u.val i)) = b.term (graph x) u.val := by
    simp only [map_mul, map_prod, map_zpow₀, IntermediateField.algebraMap_apply,
      hcoe, hy, ExpBlock.term, graph, character]
  have hsum (s : Finset ↥b.support) :
      algebraMap F ℂ (∑ u ∈ s, a u * (∏ i, y i ^ u.val i)) =
      ∑ u ∈ s.image Subtype.val, b.term (graph x) u := by
    rw [map_sum, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    exact Finset.sum_congr rfl fun u _ => hterm u
  refine ⟨a, ?_, haV, ?_, ?_⟩
  · intro u hu
    apply hmin.2.1 u.val u.property
    rw [← hterm u, hu, zero_mul, map_zero]
  · have hfull : (Finset.univ : Finset ↥b.support).image Subtype.val = b.support := by
      ext u
      constructor
      · intro hu
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
        exact v.property
      · intro hu
        exact Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩
    apply (algebraMap F ℂ).injective
    rw [hsum, hfull, hmin.2.2.1, map_zero]
  · intro s hne hproper hz
    have hsub : s.image Subtype.val ⊂ b.support := by
      constructor
      · intro u hu
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
        exact v.property
      · intro h
        apply hproper
        apply Finset.Subset.antisymm (Finset.subset_univ _)
        intro u _
        obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (h u.property)
        exact (Subtype.ext he : v = u) ▸ hv
    apply hmin.2.2.2 _ hsub (hne.image _)
    rw [← hsum, hz, map_zero]

end Q475
