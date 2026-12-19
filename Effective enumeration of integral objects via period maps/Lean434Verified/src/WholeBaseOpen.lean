import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Pullbacks

/-! # §3.1: the modification and its open chart after base change

The base map `i` need only be an isomorphism over `O`. In particular the
argument applies to a closed immersion into a reduced base without using
reducedness, density, or any finiteness property of the cover.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace Positive.Whole

universe u
variable {Z C N V X : Scheme.{u}}

/-- Over `p ⁻¹ᵁ O` the first projection is the base change of `i ∣_ O`. -/
theorem isIso_pullback_fst_restrict (i : C ⟶ Z) (O : Z.Opens) [IsIso (i ∣_ O)]
    (p : N ⟶ Z) : IsIso (pullback.fst p i ∣_ p ⁻¹ᵁ O) := by
  have outer := (isPullback_morphismRestrict (pullback.fst p i) (p ⁻¹ᵁ O)).paste_vert
    (IsPullback.of_hasPullback p i)
  rw [← morphismRestrict_ι p O] at outer
  exact (outer.of_bot' (isPullback_morphismRestrict i O)).isIso_fst_of_isIso

/-- The base-changed modification still induces an isomorphism over the same open. -/
theorem isIso_pullback_comp_restrict (i : C ⟶ Z) (O : Z.Opens) [IsIso (i ∣_ O)]
    (p : N ⟶ Z) [hp : IsIso (p ∣_ O)] : IsIso ((pullback.fst p i ≫ p) ∣_ O) := by
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' (isIso_pullback_fst_restrict i O p) hp

/-- Lift the given open chart through the inverse of the restricted projection.
The cover `q` is arbitrary; only the chart `j` needs to be an open immersion. -/
theorem exists_openImmersion_pullback_fst (i : C ⟶ Z) (O : Z.Opens) [IsIso (i ∣_ O)]
    (p : N ⟶ Z) (q : V ⟶ N) (j : X ⟶ V) [IsOpenImmersion j]
    (hr : Set.range (j ≫ q ≫ p) ⊆ (O : Set Z)) :
    ∃ j' : X ⟶ pullback q (pullback.fst p i),
      IsOpenImmersion j' ∧ j' ≫ pullback.fst q (pullback.fst p i) = j := by
  let U := q ⁻¹ᵁ (p ⁻¹ᵁ O)
  let r := pullback.fst q (pullback.fst p i)
  have := isIso_pullback_fst_restrict i O p
  have : IsIso (r ∣_ U) := isIso_pullback_fst_restrict (pullback.fst p i) (p ⁻¹ᵁ O) q
  have hU : Set.range j ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hr ⟨x, rfl⟩
  let j₀ := IsOpenImmersion.lift U.ι j hU
  refine ⟨j₀ ≫ inv (r ∣_ U) ≫ (r ⁻¹ᵁ U).ι, by infer_instance, ?_⟩
  change (j₀ ≫ inv (r ∣_ U) ≫ (r ⁻¹ᵁ U).ι) ≫ r = j
  rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  exact IsOpenImmersion.lift_fac ..

#print axioms isIso_pullback_fst_restrict
#print axioms isIso_pullback_comp_restrict
#print axioms exists_openImmersion_pullback_fst

end Positive.Whole
