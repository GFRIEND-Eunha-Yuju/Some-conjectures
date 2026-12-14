import Mathlib

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Q473.Variety

variable (K : Type) [Field K]

/-- The geometric point of the base field determined by its algebraic closure. -/
def geometricSpec : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))

variable {K}

private def galoisRingMap (σ : Field.absoluteGaloisGroup K) :
    CommRingCat.of (AlgebraicClosure K) ⟶ CommRingCat.of (AlgebraicClosure K) :=
  CommRingCat.ofHom
    (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from σ).toAlgHom.toRingHom

/-- The action on the geometric point is contravariant in the field automorphism. -/
def specAction (σ : Field.absoluteGaloisGroup K) :
    geometricSpec K ⟶ geometricSpec K :=
  Over.homMk (Spec.map (galoisRingMap σ)) (by
    change Spec.map (galoisRingMap σ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from σ).commutes x)

@[simp] theorem specAction_one :
    specAction (1 : Field.absoluteGaloisGroup K) = 𝟙 (geometricSpec K) := by
  ext1
  change Spec.map (𝟙 (CommRingCat.of (AlgebraicClosure K))) = 𝟙 _
  exact Spec.map_id _

theorem specAction_mul (σ τ : Field.absoluteGaloisGroup K) :
    specAction (σ * τ) = specAction σ ≫ specAction τ := by
  ext1
  change Spec.map (galoisRingMap τ ≫ galoisRingMap σ) =
    Spec.map (galoisRingMap σ) ≫ Spec.map (galoisRingMap τ)
  exact Spec.map_comp _ _

end Q473.Variety
