import TestComponent52Compare
import TestSplit52

/-! # Splitting the bad arrows over one finite extension

The field is chosen before the projective model. It depends only on the
atlas map and the arithmetic node, not on any choice of coordinates,
resolution, groupoid action or complex place. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive.Whole.IsolatedCentre
namespace Positive.Whole.AtlasAction.ArithmeticStage
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {X S : Scheme.{0}} {K : IntermediateField ℚ ℂ} [NumberField K]
  {D : Atlas S} [QuasiCompact D.t] (a : X ⟶ D.U)
  {π : X ⟶ Sp K} [LocallyOfFiniteType π]

omit [NumberField K] in
private theorem finite_inclusion {F : IntermediateField ℚ ℂ} [NumberField F] (h : K ≤ F) :
    IsFinite (Sp.map (IntermediateField.inclusion h).toRingHom) := by
  let i := IntermediateField.inclusion h
  let := i.toRingHom.toAlgebra
  have : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq fun x ↦ (i.commutes x).symm
  have : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
  exact (IsFinite.SpecMap_iff (CommRingCat.ofHom i.toRingHom)).mpr this

theorem split_after_extension (hf : (closedPoints X \ (π.smoothLocus : Set X)).Finite) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (h : K ≤ F),
      ∀ {Y : Scheme.{0}} (u : Y ⟶ X) (πF : Y ⟶ Sp F) [LocallyOfFiniteType πF],
        IsPullback u πF π (Sp.map (IntermediateField.inclusion h).toRingHom) →
        (closedPoints Y \ (πF.smoothLocus : Set Y)).Finite ∧ SplitArrows (u ≫ a) πF := by
  have := LocallyOfFiniteType.jacobsonSpace π
  obtain ⟨he,hc⟩ := closed_complement π.smoothLocus.isOpen hf
  let t := pullback.snd D.t a
  have := Positive.Output.AtlasDiagonal.locallyQuasiFinite_of_formallyUnramified t
  have := LocallyOfFiniteType.jacobsonSpace (t ≫ π)
  let T := t ⁻¹' (π.smoothLocus : Set X)ᶜ
  have ht : T.Finite := t.finite_preimage he
  have ct : ∀ x ∈ T, IsClosed {x} := fun x hx ↦ closed_arrow t x (hc _ hx)
  obtain ⟨F,_,h,sp⟩ := Split52.exists_split (t ≫ π) T ht ct
  refine ⟨F,‹NumberField F›,h,?_⟩
  intro Y u πF _ sq
  have eo := smoothLocus_field_pullback sq
  constructor
  · have : IsFinite u := MorphismProperty.of_isPullback (P := @IsFinite) sq.flip (finite_inclusion h)
    apply (u.finite_preimage he).subset
    intro y hy
    rw [← eo] at hy
    exact hy.2
  · let t' := pullback.snd D.t (u ≫ a)
    let l := pullback.lift (pullback.fst D.t (u ≫ a)) (t' ≫ u)
      (show _ ≫ D.t = _ ≫ a by rw [Category.assoc]; exact pullback.condition)
    have el : l ≫ t = t' ≫ u := pullback.lift_snd ..
    have sl : IsPullback l t' t u := by
      apply IsPullback.of_right _ el (IsPullback.of_hasPullback D.t a)
      rw [show l ≫ pullback.fst D.t a = _ from pullback.lift_fst ..]
      exact IsPullback.of_hasPullback D.t (u ≫ a)
    intro y hy
    apply sp l _ (sl.paste_vert sq) y
    change (l ≫ t) y ∉ π.smoothLocus
    rw [el]
    rw [← eo] at hy
    exact hy

#print axioms split_after_extension
end Positive.Whole.AtlasAction.ArithmeticStage
end
