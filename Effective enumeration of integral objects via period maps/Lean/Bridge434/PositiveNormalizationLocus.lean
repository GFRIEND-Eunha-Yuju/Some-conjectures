import Mathlib
import OAI.NumberTheory.Transcendence.Geo.Point.Local

open AlgebraicGeometry CategoryTheory
namespace Positive
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {V T N Z : Scheme.{u}} (j : V ⟶ T) (q : T ⟶ N) (p : N ⟶ Z)
  (D : Z.Opens) [IsIso (p ∣_ D)] (h : Set.range (j ≫ q ≫ p) ⊆ (D : Set Z))

include h in
theorem normalization_locus [IsOpenImmersion j] [Etale q] :
    Etale (j ≫ q ≫ p) ∧
      ∀ {S : Scheme.{u}} (x y : S ⟶ V), x ≫ j ≫ q ≫ p = y ≫ j ≫ q ≫ p →
        x ≫ j ≫ q = y ≫ j ≫ q := by
  have hr : Set.range (j ≫ q) ⊆ Set.range (p ⁻¹ᵁ D).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨v,rfl⟩
    exact h ⟨v,rfl⟩
  let d := IsOpenImmersion.lift (p ⁻¹ᵁ D).ι (j ≫ q) hr
  have hd : d ≫ (p ⁻¹ᵁ D).ι = j ≫ q := IsOpenImmersion.lift_fac .. 
  have he : d ≫ (p ∣_ D) ≫ D.ι = j ≫ q ≫ p := by
    rw [morphismRestrict_ι, ← Category.assoc, hd, Category.assoc]
  constructor
  · have hd' : Etale (d ≫ (p ⁻¹ᵁ D).ι) := by rw [hd]; infer_instance
    have hd'' : Etale d := Etale.of_comp d (p ⁻¹ᵁ D).ι
    rw [← he]
    infer_instance
  · intro S x y hxy
    have hEq : x ≫ d = y ≫ d := by
      rw [← cancel_mono ((p ∣_ D) ≫ D.ι), Category.assoc, Category.assoc, he]
      exact hxy
    rw [← hd, ← Category.assoc, ← Category.assoc y, hEq]

include h in
theorem normalization_locus_pt [IsOpenImmersion j] [Etale q]
    {F : Type u} [Field F] (x y : V.pt F)
    (hxy : (j ≫ q ≫ p).pt x = (j ≫ q ≫ p).pt y) :
    (j ≫ q).pt x = (j ≫ q).pt y :=
  Scheme.pt.ext ((normalization_locus j q p D h).2 x.hom y.hom
    (congrArg Scheme.pt.hom hxy))

end Positive
