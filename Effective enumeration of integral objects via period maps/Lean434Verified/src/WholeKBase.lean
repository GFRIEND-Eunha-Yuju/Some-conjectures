import PositiveSaturatedChart
import OAI.NumberTheory.Transcendence.Geo.Point.Aff

/-! # Base change of a closed chart from `K` to `qbar` -/

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External

namespace Positive.Whole

variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme}
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ}

/-- Base change the closed immersion along the scalar extension of the ambient tensor chart.
The resulting square over `K` is Cartesian and the map to the atlas is unchanged. -/
theorem exists_closed_chart_baseChange (T : Chart D U A B d w k)
    {Z₀ : Scheme.{0}} (i : Z₀ ⟶ Sp (K ⊗[ℤ] U)) [IsClosedImmersion i] :
    let π := i ≫ Sp.map (algebraMap K (K ⊗[ℤ] U))
    let α := i ≫ Sp.map (Algebra.TensorProduct.includeRight :
      U →ₐ[ℤ] K ⊗[ℤ] U).toRingHom ≫ T.u.inv
    ∃ (Z' : Scheme.{0}) (ι' : Z' ⟶ Sp (qbar ⊗[ℤ] U)) (_ : IsClosedImmersion ι') (t : Z' ⟶ Z₀),
      IsPullback t (ι' ≫ scalarProjection U) π (jointBase K) ∧
      t ≫ α = ι' ≫ chartProjection T := by
  let b := Sp.map (Algebra.TensorProduct.includeRight : U →ₐ[ℤ] qbar ⊗[ℤ] U).toRingHom
  let r := Sp.map (Algebra.TensorProduct.includeRight : U →ₐ[ℤ] K ⊗[ℤ] U).toRingHom
  have hK := Sp.pb_tensor ℤ K U
  have hQ := Sp.pb_tensor ℤ qbar U
  -- Cancel the `K` tensor square from the rectangle over `Spec ℤ`.
  rw [specZIsTerminal.hom_ext (Sp.map (algebraMap ℤ qbar))
    (jointBase K ≫ Sp.map (algebraMap ℤ K))] at hQ
  let f := hK.lift (scalarProjection U ≫ jointBase K) b (specZIsTerminal.hom_ext ..)
  have hf : IsPullback f (scalarProjection U) (Sp.map (algebraMap K (K ⊗[ℤ] U)))
      (jointBase K) := (hQ.of_bot' hK).flip
  have hr : f ≫ r = b := hK.lift_snd ..
  refine ⟨pullback i f, pullback.snd i f, inferInstance, pullback.fst i f,
    (IsPullback.of_hasPullback i f).paste_vert hf, ?_⟩
  change pullback.fst i f ≫ i ≫ r ≫ T.u.inv = pullback.snd i f ≫ b ≫ T.u.inv
  rw [pullback.condition_assoc, ← Category.assoc f, hr]

#print axioms exists_closed_chart_baseChange

end Positive.Whole
