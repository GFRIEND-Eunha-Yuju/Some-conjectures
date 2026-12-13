import Mathlib

namespace ELV
open EuclideanGeometry

/-- Three distinct points on the unit circle span the plane. -/
theorem circleSpan {n : ℕ} (hn : 3 ≤ n) (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (hp : Function.Injective p) (h : ∀ i, ‖p i‖ = 1) :
    affineSpan ℝ (Set.range p) = ⊤ := by
  have hs : Cospherical (Set.range p) := by
    refine ⟨0, 1, ?_⟩
    rintro _ ⟨i, rfl⟩
    simpa using h i
  let f : Fin 3 → Fin n := Fin.castLE hn
  have hf : Function.Injective f := fun i j hij => Fin.ext (congrArg (fun x : Fin n => x.val) hij)
  have hsub : Set.range (p ∘ f) ⊆ Set.range p := by
    rintro _ ⟨i, rfl⟩
    exact Set.mem_range_self (f i)
  have hi := hs.affineIndependent hsub (hp.comp hf)
  rw [affineIndependent_iff_not_collinear] at hi
  have hnc : ¬ Collinear ℝ (Set.range p) := fun hc => hi (hc.subset hsub)
  rw [collinear_iff_finrank_le_one] at hnc
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty
    ⟨p (f 0), subset_affineSpan ℝ _ (Set.mem_range_self _)⟩).mp
  rw [direction_affineSpan]
  apply Submodule.eq_top_of_finrank_eq
  refine le_antisymm (Submodule.finrank_le _) ?_
  rw [finrank_euclideanSpace_fin]
  omega

end ELV

