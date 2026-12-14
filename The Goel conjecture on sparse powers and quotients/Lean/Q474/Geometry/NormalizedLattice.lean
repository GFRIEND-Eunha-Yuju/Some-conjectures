import Q474.Geometry.SupportDifferences

/-! Normalizing each equation produces a family of full rational rank. -/

namespace Q474.Geometry

variable {M N ι : Type*} [AddCommGroup M] [AddCommGroup N]
  (S : ι → Finset M) (a : ∀ i, ↥(S i))
  (e : characterSaturation (supportDifferenceLattice S) ≃ₗ[ℤ] N)

/-- A support in coordinates on the quotient torus. -/
noncomputable def quotientSupport (i : ι) : Finset N := by
  classical
  exact (S i).attach.image (fun u => e (normalizedWeight S (a i) u))

theorem mem_quotientSupport {i : ι} (u : ↥(S i)) :
    e (normalizedWeight S (a i) u) ∈ quotientSupport S a e i := by
  classical
  exact Finset.mem_image.mpr ⟨u, Finset.mem_attach _ _, rfl⟩

/-- If the new supports contain the normalized weights, their differences
generate the whole quotient character lattice after saturation. -/
theorem normalized_supports_full (T : ι → Finset N)
    (ht : ∀ i, ∀ u : ↥(S i), e (normalizedWeight S (a i) u) ∈ T i) :
    characterSaturation (supportDifferenceLattice T) = ⊤ := by
  have hsub : supportDifferenceLattice S ≤
      ((supportDifferenceLattice T).comap e.toLinearMap).map
        (characterSaturation (supportDifferenceLattice S)).subtype := by
    apply (supportDifferenceLattice_le_iff S _).2
    intro i x hx y hy
    refine ⟨normalizedWeight S (a i) ⟨x, hx⟩ - normalizedWeight S (a i) ⟨y, hy⟩,
      ?_, ?_⟩
    · change e (_ - _) ∈ supportDifferenceLattice T
      rw [map_sub]
      exact supportDifference_mem T (ht i ⟨x, hx⟩) (ht i ⟨y, hy⟩)
    · change (x - (a i).val) - (y - (a i).val) = x - y
      exact sub_sub_sub_cancel_right _ _ _
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨n, hn, hnx⟩ := (mem_characterSaturation _ _).1 x.property
  obtain ⟨w, hw, hwx⟩ := hsub hnx
  have he : w = n • x := Subtype.ext hwx
  apply (mem_characterSaturation _ _).2
  refine ⟨n, hn, ?_⟩
  rw [← map_smul, ← he]
  exact hw

theorem quotientSupport_full :
    characterSaturation (supportDifferenceLattice (quotientSupport S a e)) = ⊤ :=
  normalized_supports_full S a e _ fun _ u => mem_quotientSupport S a e u

end Q474.Geometry
