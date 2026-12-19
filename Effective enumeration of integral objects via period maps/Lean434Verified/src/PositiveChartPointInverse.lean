import PositiveBaseCoords
import PositiveSaturatedChart

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 2600
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)

theorem chartPoint_inverse (c : Sp qbar ⟶ Sp (qbar ⊗[ℤ] U))
    (hc : c ≫ scalarProjection U = 𝟙 _) :
    chartPoint T (c ≫ chartProjection T) = c := by
  have hs : (Sp.pre c).comp
      (Algebra.TensorProduct.includeLeft : qbar →ₐ[ℤ] qbar ⊗[ℤ] U).toRingHom =
      RingHom.id qbar := by
    apply ZeroJoin.ring_ext
    change Sp.map ((Sp.pre c).comp
      (Algebra.TensorProduct.includeLeft : qbar →ₐ[ℤ] qbar ⊗[ℤ] U).toRingHom) =
      Sp.map (RingHom.id qbar)
    rw [Sp.map_comp, Sp.map_pre, Sp.map_id]
    exact hc
  have he : coord T.u (c ≫ chartProjection T) = (Sp.pre c).comp
      (Algebra.TensorProduct.includeRight : U →ₐ[ℤ] qbar ⊗[ℤ] U).toRingHom := by
    apply ZeroJoin.ring_ext
    rw [coord_spec]
    change (c ≫ chartProjection T) ≫ T.u.hom = Sp.map ((Sp.pre c).comp
      (Algebra.TensorProduct.includeRight : U →ₐ[ℤ] qbar ⊗[ℤ] U).toRingHom)
    rw [Sp.map_comp, Sp.map_pre, Category.assoc, chartProjection, Category.assoc,
      Iso.inv_hom_id, Category.comp_id] <;> rfl
  change Sp.map (tensorEval (coord T.u (c ≫ chartProjection T))) = c
  rw [he, ← tensor_lift (Sp.pre c) (fun a => DFunLike.congr_fun hs a), Sp.map_pre]

theorem baseCoords_chartPoint {X : Scheme.{0}} (x : X.pt qbar)
    (p : X ⟶ Sp (qbar ⊗[ℤ] U)) (y : Sp qbar ⟶ D.U) (h : x.hom ≫ p = chartPoint T y) :
    ∀ i, x.eval (baseCoords T.l p i) = coordinates T y i := by
  have he : p.pt x = Sp.pt (tensorEval (coord T.u y)) := Scheme.pt.ext h
  intro i
  rw [baseCoords, p.eval_spCoord, he, Sp.toRingHom_pt, tensorEval_right] <;> rfl

#print axioms chartPoint_inverse
#print axioms baseCoords_chartPoint
end Positive
