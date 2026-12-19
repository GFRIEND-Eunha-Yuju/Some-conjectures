import PositiveSaturatedTensor
import PositiveSaturated
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)
  (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)

def scalarProjection (U : Type) [CommRing U] :
    Spec (CommRingCat.of (qbar ⊗[ℤ] U)) ⟶ Spec (CommRingCat.of qbar) :=
  Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeft : qbar →ₐ[ℤ] qbar ⊗[ℤ] U).toRingHom)

def chartProjection : Spec (CommRingCat.of (qbar ⊗[ℤ] U)) ⟶ D.U :=
  Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : U →ₐ[ℤ] qbar ⊗[ℤ] U).toRingHom) ≫ T.u.inv

def chartPoint (x : Spec (CommRingCat.of qbar) ⟶ D.U) :
    Spec (CommRingCat.of qbar) ⟶ Spec (CommRingCat.of (qbar ⊗[ℤ] U)) :=
  Spec.map (CommRingCat.ofHom (tensorEval (coord T.u x)))

@[reassoc] theorem chartPoint_scalar (x : Spec (CommRingCat.of qbar) ⟶ D.U) :
    chartPoint T x ≫ scalarProjection U = 𝟙 _ := by
  unfold chartPoint scalarProjection
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  ext a
  exact congrArg (fun y : qbar => (y : ℂ)) (tensorEval_left (coord T.u x) a)

@[reassoc] theorem chartPoint_proj (x : Spec (CommRingCat.of qbar) ⟶ D.U) :
    chartPoint T x ≫ chartProjection T = x := by
  unfold chartPoint chartProjection
  rw [← Category.assoc, ← Spec.map_comp]
  have he : CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : U →ₐ[ℤ] qbar ⊗[ℤ] U).toRingHom ≫
        CommRingCat.ofHom (tensorEval (coord T.u x)) = CommRingCat.ofHom (coord T.u x) := by
    ext a
    exact congrArg (fun y : qbar => (y : ℂ)) (tensorEval_right (coord T.u x) a)
  rw [he, coord_spec, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem chart_polynomial (t : qbar ⊗[ℤ] U) :
    ∃ p : MvPolynomial (Fin k) qbar, ∀ x : Spec (CommRingCat.of qbar) ⟶ D.U,
      aeval (coordinates T x) p = (Spec.preimage (chartPoint T x)).hom t := by
  obtain ⟨p, hp⟩ := tensor_poly T.l T.generate t
  refine ⟨p, fun x => ?_⟩
  rw [chartPoint, Spec.preimage_map]
  exact hp (coord T.u x)

#print axioms chartPoint_scalar
#print axioms chartPoint_proj
#print axioms chart_polynomial
end
end Positive
