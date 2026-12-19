import Mathlib

open AlgebraicGeometry CategoryTheory

namespace Bridge434.Cech

universe u
variable {S B U X : Scheme.{u}} (j : S ⟶ B) [IsOpenImmersion j] (q : U ⟶ S) (ψ : X ⟶ U)

theorem etale_of_open_base [Etale (ψ ≫ q ≫ j)] : Etale (ψ ≫ q) := by
  letI : Etale ((ψ ≫ q) ≫ j) := by rw [Category.assoc]; infer_instance
  exact Etale.of_comp (ψ ≫ q) j

theorem point_of_open_base (x : X) (y : S) (h : (ψ ≫ q ≫ j) x = j y) :
    (ψ ≫ q) x = y := by
  apply j.isOpenEmbedding.injective
  simpa only [Scheme.Hom.comp_apply] using h

end Bridge434.Cech
