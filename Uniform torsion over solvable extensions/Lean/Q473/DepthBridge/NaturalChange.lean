import Q473.DepthBridge.NaturalDescent
import Q473.DepthBridge.FixedChange

/-! Ground-field endomorphisms after an intermediate extension or a
geometric base change, with the original geometric point as reference. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.ModelBridge
namespace Q473.DepthBridge

variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}

/-- The same construction works for infinite intermediate fields. -/
def naturalFieldRingEquiv (F : IntermediateField K (AlgebraicClosure K))
    (B : PullbackModel A (baseSpecMap F)) :
    B.variety.NaturalEnd ≃+* ↥(fixedEndRing A F) :=
  (naturalFixedRingEquiv B.variety).trans (fixedChangeEquiv F B)

theorem naturalFieldRingEquiv_apply (F : IntermediateField K (AlgebraicClosure K))
    (B : PullbackModel A (baseSpecMap F)) (e : B.variety.NaturalEnd)
    (x : B.variety.Points) :
    (naturalFieldRingEquiv F B e).val (B.geometricPoints (closureIso F) x) =
      B.geometricPoints (closureIso F) (B.variety.endPoints e x) :=
  fixedChangeEquiv_apply F B (naturalFixedRingEquiv B.variety e) x

private theorem fixed_over_closed {L : Type} [Field L] [IsAlgClosed L]
    (B : AbelianVariety L) : fixedEndRing B ⊥ = geometricEndRing B := by
  apply le_antisymm (fun _ hx => hx.1)
  intro f hf
  refine ⟨hf, ?_⟩
  intro σ _ x
  have eq : σ = 1 := by
    apply AlgEquiv.ext
    intro z
    obtain ⟨a,rfl⟩ := (show Function.Bijective (algebraMap L (AlgebraicClosure L)) from
      IsAlgClosed.algebraMap_bijective_of_isIntegral).surjective z
    exact σ.commutes a
  subst σ
  change f ((1 : Field.absoluteGaloisGroup L) • x) =
    (1 : Field.absoluteGaloisGroup L) • f x
  rw [one_smul, one_smul]

private def overClosedIso (k : Type) [Field k] :
    geometricSpec k ≅ (Over.map (geometricSpec k).hom).obj (geometricSpec (AlgebraicClosure k)) := by
  let L := AlgebraicClosure k
  let e : CommRingCat.of L ≅ CommRingCat.of (AlgebraicClosure L) :=
    (RingEquiv.ofBijective (algebraMap L (AlgebraicClosure L))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).toCommRingCatIso
  let i : Spec (.of L) ≅ Spec (.of (AlgebraicClosure L)) :=
    { hom := Spec.map e.inv
      inv := Spec.map e.hom
      hom_inv_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
      inv_hom_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id] }
  refine Over.isoMk i ?_
  change i.hom ≫ i.inv ≫ (geometricSpec k).hom = (geometricSpec k).hom
  exact i.hom_inv_id_assoc (show Spec (.of L) ⟶ Spec (.of k) from (geometricSpec k).hom)

def naturalGeometricRingEquiv (B : PullbackModel A (geometricSpec K).hom) :
    B.variety.NaturalEnd ≃+* ↥(geometricEndRing A) := by
  refine RingEquiv.trans ?_ (geometricChangeEquiv B (overClosedIso K))
  rw [← fixed_over_closed B.variety]
  exact naturalFixedRingEquiv B.variety

end Q473.DepthBridge
