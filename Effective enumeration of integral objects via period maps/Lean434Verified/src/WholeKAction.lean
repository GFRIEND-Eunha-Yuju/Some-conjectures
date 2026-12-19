import PositiveSaturatedChart
import PositiveSpreadDiagram
import FieldJointTable
import OAI.NumberTheory.Transcendence.Geo.Point.Aff
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-! # Descent of the node action from `qbar` to the given number field -/

open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence Q478.External
open scoped TensorProduct

namespace Positive.Whole
noncomputable section

variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
    {D : Atlas (placeOpen K s).toScheme}
    {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
    {d w k : ℕ} (T : Chart D U A B d w k)

/-- The scalar projection of the tensor chart over `K`. -/
abbrev kScalarProjection (K : IntermediateField ℚ ℂ) (U : Type) [CommRing U] :
    Sp (K ⊗[ℤ] U) ⟶ Sp K :=
  Sp.map (algebraMap K (K ⊗[ℤ] U))

/-- The chart projection over `K`, expressed in the given atlas. -/
abbrev kChartProjection : Sp (K ⊗[ℤ] U) ⟶ D.U :=
  Sp.map (Algebra.TensorProduct.includeRight : U →ₐ[ℤ] K ⊗[ℤ] U).toRingHom ≫ T.u.inv

/-- The two projections determine the action map. After the surjective base change
its image lies in the node, and reducedness of the arrow space gives the lift. -/
theorem node_action_over_K [NumberField K] {Z₀ Z : Scheme.{0}}
    [AlgebraicGeometry.IsReduced Z₀] (i : Z₀ ⟶ Sp (K ⊗[ℤ] U)) [IsClosedImmersion i]
    (f : Z ⟶ Z₀) (ι : Z ⟶ Sp (qbar ⊗[ℤ] U))
    (sq : IsPullback f (ι ≫ scalarProjection U) (i ≫ kScalarProjection K U) (jointBase K))
    (hc : f ≫ i ≫ kChartProjection T = ι ≫ chartProjection T)
    (ha : HasAction D (ι ≫ chartProjection T) (ι ≫ scalarProjection U)) :
    HasAction D (i ≫ kChartProjection T) (i ≫ kScalarProjection K U) := by
  let α := i ≫ kChartProjection T
  let π := i ≫ kScalarProjection K U
  let r := pullback.fst D.t α
  let p := pullback.snd D.t α
  have hred : AlgebraicGeometry.IsReduced (pullback D.t α) := Smooth.isReduced p
  -- The proposed action has the old scalar coordinate and the source of the arrow.
  have prod : IsPullback (kScalarProjection K U) (kChartProjection T)
      (Sp.map (algebraMap ℤ K)) (T.u.hom ≫ Sp.map (algebraMap ℤ U)) := by
    refine (Sp.pb_tensor ℤ K U).of_iso (Iso.refl _) (Iso.refl _) T.u.symm (Iso.refl _)
      ?_ ?_ ?_ ?_ <;> simp [kScalarProjection, kChartProjection]
  have eq : (p ≫ π) ≫ Sp.map (algebraMap ℤ K) =
      (r ≫ D.s) ≫ T.u.hom ≫ Sp.map (algebraMap ℤ U) := specZIsTerminal.hom_ext _ _
  let G := prod.lift (p ≫ π) (r ≫ D.s) eq
  have gπ : G ≫ kScalarProjection K U = p ≫ π := prod.lift_fst ..
  have gα : G ≫ kChartProjection T = r ≫ D.s := prod.lift_snd ..
  -- Pull the arrow space back along `f`; its projection `q` is surjective.
  have hb : Surjective (jointBase K) :=
    ⟨fun y ↦ ⟨IsLocalRing.closedPoint qbar, Subsingleton.elim _ y⟩⟩
  have hf : Surjective f := MorphismProperty.of_isPullback sq.flip hb
  let q := pullback.fst p f
  let z := pullback.snd p f
  have hq : Surjective q := MorphismProperty.of_isPullback (IsPullback.of_hasPullback p f).flip hf
  have e : q ≫ p = z ≫ f := pullback.condition
  have ep : f ≫ π = (ι ≫ scalarProjection U) ≫ jointBase K := sq.w
  change f ≫ α = ι ≫ chartProjection T at hc
  have er : r ≫ D.t = p ≫ α := pullback.condition
  have ev : (q ≫ r) ≫ D.t = z ≫ ι ≫ chartProjection T := by
    rw [Category.assoc, er, ← Category.assoc, e, Category.assoc, hc]
  let v := pullback.lift (q ≫ r) z ev
  have vr : v ≫ pullback.fst D.t (ι ≫ chartProjection T) = q ≫ r := pullback.lift_fst ..
  have vz : v ≫ pullback.snd D.t (ι ≫ chartProjection T) = z := pullback.lift_snd ..
  obtain ⟨h, hp, hr⟩ := ha
  have comm : (v ≫ h ≫ f) ≫ i = q ≫ G := by
    apply prod.hom_ext
    · rw [Category.assoc _ i, Category.assoc q, gπ]
      change (v ≫ h ≫ f) ≫ π = q ≫ p ≫ π
      rw [← Category.assoc q, e, Category.assoc z, Category.assoc v, Category.assoc h,
        ep, ← Category.assoc h, hp, Category.assoc, ← Category.assoc v, vz]
    · rw [Category.assoc _ i, Category.assoc q, gα]
      change (v ≫ h ≫ f) ≫ α = q ≫ r ≫ D.s
      rw [Category.assoc v, Category.assoc h, hc, hr, ← Category.assoc v, vr, Category.assoc]
  have sub : Set.range G ⊆ Set.range i := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := q.surjective x
    exact ⟨(v ≫ h ≫ f) y, by rw [← Scheme.Hom.comp_apply, comm, Scheme.Hom.comp_apply]⟩
  obtain ⟨l, hl⟩ := IsClosedImmersion.exists_lift_of_reduced G i sub
  have lift_eq {Y : Scheme.{0}} (a : Sp (K ⊗[ℤ] U) ⟶ Y) : l ≫ i ≫ a = G ≫ a := by
    rw [← Category.assoc, hl]
  exact ⟨l, (lift_eq (kScalarProjection K U)).trans gπ, (lift_eq (kChartProjection T)).trans gα⟩

#print axioms node_action_over_K

end
end Positive.Whole
