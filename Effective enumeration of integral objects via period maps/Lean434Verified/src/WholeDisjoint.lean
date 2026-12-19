import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus

/-! # Isomorphisms over opens supported on complementary summands -/

open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Vojta.Geometry

namespace Positive.Whole

universe u
variable {A B X Z : Scheme.{u}}

/-- If the other summand misses `U`, the open immersion of the first summand
becomes surjective over `U`, so its restriction can be cancelled. -/
private lemma isIso_restrict_of_complement (i : A ⟶ X) (j : B ⟶ X) [IsOpenImmersion i]
    (p : X ⟶ Z) (U : Z.Opens) (hc : IsCompl (Set.range i) (Set.range j))
    (hi : IsIso ((i ≫ p) ∣_ U)) (hj : Disjoint (Set.range (j ≫ p)) (U : Set Z)) :
    IsIso (p ∣_ U) := by
  have : IsIso (i ∣_ p ⁻¹ᵁ U) := by
    refine (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, ?_⟩
    rw [surjective_iff]
    intro x
    change x ∈ Set.range (i ∣_ p ⁻¹ᵁ U)
    rw [range_fst_of_isPullback (isPullback_morphismRestrict i (p ⁻¹ᵁ U))]
    change x.val ∈ Set.range i
    rw [← hc.symm.compl_eq]
    rintro ⟨b, hb⟩
    exact Set.disjoint_left.mp hj ⟨b, by rw [Scheme.Hom.comp_apply, hb]⟩ x.property
  rw [morphismRestrict_comp] at hi
  exact (isIso_comp_left_iff (i ∣_ p ⁻¹ᵁ U) (p ∣_ U)).mp hi

/-- The entire restriction over `U` comes from the left summand. -/
theorem isIso_coprod_desc_restrict_left (f : A ⟶ Z) (g : B ⟶ Z) (U : Z.Opens)
    [IsIso (f ∣_ U)] (hg : Disjoint (Set.range g) (U : Set Z)) :
    IsIso ((coprod.desc f g) ∣_ U) := by
  refine isIso_restrict_of_complement coprod.inl coprod.inr _ _ (isCompl_range_inl_inr A B) ?_ ?_
  · rw [coprod.inl_desc]; infer_instance
  · rwa [coprod.inr_desc]

/-- The entire restriction over `W` comes from the right summand. -/
theorem isIso_coprod_desc_restrict_right (f : A ⟶ Z) (g : B ⟶ Z) (W : Z.Opens)
    [IsIso (g ∣_ W)] (hf : Disjoint (Set.range f) (W : Set Z)) :
    IsIso ((coprod.desc f g) ∣_ W) := by
  refine isIso_restrict_of_complement coprod.inr coprod.inl _ _ (isCompl_range_inl_inr A B).symm ?_ ?_
  · rw [coprod.inr_desc]; infer_instance
  · rwa [coprod.inl_desc]

/-- Glue the two restrictions in the isomorphism locus of the coproduct map. -/
theorem isIso_coprod_desc_restrict_sup (f : A ⟶ Z) (g : B ⟶ Z) (U W : Z.Opens)
    [IsIso (f ∣_ U)] [IsIso (g ∣_ W)]
    (hf : Disjoint (Set.range f) (W : Set Z)) (hg : Disjoint (Set.range g) (U : Set Z)) :
    IsIso ((coprod.desc f g) ∣_ (U ⊔ W)) :=
  isIso_restrict_iff.mpr (sup_le
    (isIso_restrict_iff.mp (isIso_coprod_desc_restrict_left f g U hg))
    (isIso_restrict_iff.mp (isIso_coprod_desc_restrict_right f g W hf)))

#print axioms isIso_coprod_desc_restrict_left
#print axioms isIso_coprod_desc_restrict_right
#print axioms isIso_coprod_desc_restrict_sup

end Positive.Whole
