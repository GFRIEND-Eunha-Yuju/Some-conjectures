import Q473.ModelBridge.EndActionGeometry
import Q473.Variety.Complex

/-! Evaluation of geometric endomorphisms at a chosen complex point of the base. -/

noncomputable section
open Q473.Variety CategoryTheory AlgebraicGeometry

namespace Q473.ModelBridge

variable {K : Type} [Field K] {A : AbelianVariety K}

/-- Evaluate the family over the structure map induced by the embedding. -/
def GeometricEndFamily.complex (F : GeometricEndFamily A)
    (ι : AlgebraicClosure K →+* ℂ) : AddMonoid.End (A.ComplexPoints ι) :=
  F.app (Over.mk (Spec.map (CommRingCat.ofHom ι) ≫ (geometricSpec K).hom))
    (Over.homMk (Spec.map (CommRingCat.ofHom ι)) rfl)

/-- Extension of geometric points to complex points intertwines both actions. -/
theorem GeometricEndFamily.complex_toComplex (F : GeometricEndFamily A)
    (ι : AlgebraicClosure K →+* ℂ) (x : A.Points) :
    F.complex ι (A.toComplex ι x) = A.toComplex ι (F.app (geometricSpec K) (𝟙 _) x) := by
  let v : Over.mk (Spec.map (CommRingCat.ofHom ι) ≫ (geometricSpec K).hom) ⟶
      geometricSpec K := Over.homMk (Spec.map (CommRingCat.ofHom ι)) rfl
  have h := F.natural v (𝟙 (geometricSpec K)) x
  rw [Category.comp_id] at h
  exact h

end Q473.ModelBridge
