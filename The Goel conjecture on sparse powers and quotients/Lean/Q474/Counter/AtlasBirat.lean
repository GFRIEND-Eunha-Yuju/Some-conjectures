import Q474.Counter.AtlasCode
import Q474.Counter.ColumnTail
open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode Q474.Arithmetic
namespace Q474.Counter
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData standardAP_data standardMap_data
set_option synthInstance.maxSize 6000
variable {K α : Type} [Field K] [Fintype α] {k m n : ℕ}


local notation "T" => Sp (AddMonoidAlgebra K (Option α → ℤ))
theorem atlas_birat (r : (Bool × Option α) ≃ Fin k) {U Y X : SchFT K} [IsIntegral Y.X] [IrreducibleSpace X.X]
    (j : U ⟶ Y) (q : Y ⟶ X) (t : U ⟶ (orbitAP K r).obj)
    (e : T ⟶ X.X) [IsOpenImmersion e] [Nonempty U.X]
    [IsOpenImmersion j.hom] [IsOpenImmersion t.hom]
    (h : j.hom ≫ q.hom = (t.hom ≫ (orbitIso K r).hom) ≫ e) :
    OAI.NumberTheory.Vojta.Geometry.Birat q.hom := by
  have : IsOpenImmersion (j.hom ≫ q.hom) := by rw [h]; infer_instance
  exact ⟨U.X,j.hom,inferInstance,⟨j.hom.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩,
    inferInstance,⟨(j.hom ≫ q.hom).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩⟩

end
end Q474.Counter
