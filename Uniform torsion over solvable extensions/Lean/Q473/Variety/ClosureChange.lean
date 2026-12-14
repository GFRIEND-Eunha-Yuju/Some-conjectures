import Q473.Variety.Spec

/-! Changing the chosen algebraic closure along an intermediate field. -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Q473.Variety

variable {K : Type} [Field K] (F : IntermediateField K (AlgebraicClosure K))

/-- The structural morphism of the intermediate field over the ground field. -/
def baseSpecMap : Spec (.of F) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K F))

/-- The geometric point of the intermediate field viewed over the ground field. -/
def changedSpec : Over (Spec (.of K)) :=
  (Over.map (baseSpecMap F)).obj (geometricSpec ↥F)

private def closureEquiv : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure K := by
  letI : IsAlgClosure F (AlgebraicClosure K) :=
    ⟨inferInstance, ⟨fun x => (show IsAlgebraic K x from
      Algebra.IsAlgebraic.isAlgebraic x).tower_top F⟩⟩
  exact IsAlgClosure.equiv F (AlgebraicClosure F) (AlgebraicClosure K)

/-- The chosen identification of the two geometric points fixes the intermediate field. -/
def closureIso : geometricSpec K ≅ changedSpec F := by
  let e : CommRingCat.of (AlgebraicClosure F) ≅ CommRingCat.of (AlgebraicClosure K) :=
    (closureEquiv F).toRingEquiv.toCommRingCatIso
  let i : Spec (.of (AlgebraicClosure K)) ≅ Spec (.of (AlgebraicClosure F)) :=
    { hom := Spec.map e.hom
      inv := Spec.map e.inv
      hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
      inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id] }
  refine Over.isoMk i ?_
  change Spec.map (CommRingCat.ofHom (closureEquiv F).toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K F)) =
    Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact ((closureEquiv F).commutes (algebraMap K F x)).trans
    (IsScalarTower.algebraMap_apply K F (AlgebraicClosure K) x).symm

/-- Conjugation transports the absolute Galois action into the subgroup fixing the field. -/
theorem closureIso_action (σ : Field.absoluteGaloisGroup ↥F) :
    ∃ τ ∈ F.fixingSubgroup,
      (closureIso F).hom ≫ (Over.map (baseSpecMap F)).map (specAction σ) =
        specAction (show Field.absoluteGaloisGroup K from τ) ≫ (closureIso F).hom := by
  let e := closureEquiv F
  let s : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := σ
  let u : AlgebraicClosure K ≃ₐ[F] AlgebraicClosure K := e.symm.trans (s.trans e)
  let τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := u.restrictScalars K
  refine ⟨τ, ?_, ?_⟩
  · apply (IntermediateField.mem_fixingSubgroup_iff F τ).mpr
    intro x hx
    exact u.commutes ⟨x, hx⟩
  · ext1
    change Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom s.toAlgHom.toRingHom) =
      Spec.map (CommRingCat.ofHom τ.toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change e (s z) = e (s (e.symm (e z)))
    rw [e.symm_apply_apply]

end Q473.Variety
