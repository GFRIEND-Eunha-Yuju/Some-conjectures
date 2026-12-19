import PositiveChartFinite
import CechOpenPlace
import CechChart
import RelativeDiagonal

/-! # Finiteness of the chart projection and its complex fibres

The integral generators of a `Chart` already control the absolute finite
type of its object scheme. The given arithmetic presentation also allows
a direct comparison with the morphism of affine schemes over `Spec (𝓞 K)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence

namespace Positive.Active.ChartFiniteType
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1400
set_option synthInstance.maxHeartbeats 50000
set_option backward.isDefEq.respectTransparency false

variable {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ}

section General
variable {S : Scheme.{0}} {D : Atlas S} (T : Chart D U A B d w k)
include T

theorem obj_affine : IsAffine D.U := IsAffine.of_isIso T.u.hom

/-- The two inputs of `RelativeDiagonal.fiber_sft` already follow from the
integral generators of a chart over an arbitrary base. -/
theorem relative_inputs : IsAffine D.U ∧ LocallyOfFiniteType (terminal.from D.U) :=
  ⟨obj_affine T, chart_lft T⟩

theorem obj_sft : IsSFT (terminal.from D.U) := by
  obtain ⟨ha, ht⟩ := relative_inputs T
  exact {}

/-- No finiteness assumption on the base scheme is needed. -/
theorem projection_sft : IsSFT D.p := by
  obtain ⟨ha, ht⟩ := relative_inputs T
  have : IsLocallyNoetherian (⊤_ Scheme.{0}) :=
    isLocallyNoetherian_of_isOpenImmersion (terminalIsTerminal.uniqueUpToIso specZIsTerminal).hom
  have := LocallyOfFiniteType.isLocallyNoetherian (terminal.from D.U)
  have : AlgebraicGeometry.IsNoetherian D.U := {}
  have : LocallyOfFiniteType (D.p ≫ terminal.from S) := by
    rw [terminal.comp_from]
    infer_instance
  have := locallyOfFiniteType_of_comp D.p (terminal.from S)
  exact {}

theorem pullback_sft {X : Scheme.{0}} (b : X ⟶ S) : IsSFT (pullback.fst b D.p) :=
  MorphismProperty.of_isPullback (P := @IsSFT) (IsPullback.of_hasPullback b D.p).flip
    (projection_sft T)

end General

variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} (T : Chart D U A B d w k)

include T in
/-- The place open is separated over the affine arithmetic base. -/
theorem projection_affine : IsAffineHom D.p := by
  have := obj_affine T
  have : IsAffineHom (D.p ≫ (placeOpen K s).ι) := inferInstance
  exact IsAffineHom.of_comp D.p (placeOpen K s).ι

include T in
theorem fiber_affine (b : Sp ℂ ⟶ (placeOpen K s).toScheme) : IsAffine (pullback b D.p) := by
  have : IsAffineHom (pullback.fst b D.p) := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback b D.p).flip (projection_affine T)
  exact isAffine_of_isAffineHom (pullback.fst b D.p)

variable [Algebra (𝓞 K) U]
  (hi : T.u.hom ≫ affineMap (𝓞 K) U = D.p ≫ (placeOpen K s).ι)
  {r : ℕ} (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin r))

include hi in
/-- The chart compatibility identifies the entire chart with the restriction
of its affine presentation to the specified open. -/
theorem chart_square : IsPullback T.u.hom D.p (affineMap (𝓞 K) U) (placeOpen K s).ι := by
  refine IsPullback.mk' hi (fun _ _ _ h _ => (cancel_mono T.u.hom).mp h) ?_
  intro X a b hab
  refine ⟨a ≫ T.u.inv, by simp, ?_⟩
  apply (cancel_mono (placeOpen K s).ι).mp
  rw [Category.assoc, ← hi, Category.assoc, T.u.inv_hom_id_assoc, hab]

include hi in
/-- The complex fibre is also the base change of the displayed affine algebra
along the composite of `b` with the inclusion of the place open. -/
theorem fiber_square (b : Sp ℂ ⟶ (placeOpen K s).toScheme) :
    IsPullback (pullback.fst b D.p) (pullback.snd b D.p ≫ T.u.hom)
      (b ≫ (placeOpen K s).ι) (affineMap (𝓞 K) U) :=
  (IsPullback.of_hasPullback b D.p).paste_vert (chart_square T hi).flip

include hi Q in
theorem projection_lfp : LocallyOfFinitePresentation D.p := by
  have h : LocallyOfFinitePresentation (affineMap (𝓞 K) U) := by
    unfold affineMap
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (RingHom.finitePresentation_algebraMap.mpr Q.finitePresentation_of_isFinite)
  exact MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) (chart_square T hi) h

include hi Q in
theorem fiber_lfp (b : Sp ℂ ⟶ (placeOpen K s).toScheme) :
    LocallyOfFinitePresentation (pullback.fst b D.p) :=
  MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
    (IsPullback.of_hasPullback b D.p).flip (projection_lfp T hi Q)

include hi Q in
/-- The joint arithmetic input interface. No identification of the chosen
polynomial variables with `T.l` and no groupoid laws are required. -/
theorem of_presentation : IsAffine D.U ∧ IsSFT D.p ∧
    ∀ b : Sp ℂ ⟶ (placeOpen K s).toScheme, IsSFT (pullback.fst b D.p) := by
  have := projection_lfp T hi Q
  have := projection_affine T
  have hp : IsSFT D.p := {}
  exact ⟨obj_affine T, hp, fun b => MorphismProperty.of_isPullback (P := @IsSFT)
    (IsPullback.of_hasPullback b D.p).flip hp⟩

variable [NumberField K]

include hi Q in
/-- The equations over the ring of integers give an absolute local finite
presentation by composition through the open immersion. -/
theorem absolute_lfp : LocallyOfFinitePresentation (terminal.from D.U) := by
  have := projection_lfp T hi Q
  have := Spread.Tower.isFP_spec_finiteType (𝓞 K)
  rw [terminal.hom_ext (terminal.from D.U)
    (D.p ≫ (placeOpen K s).ι ≫ terminal.from (Spec (CommRingCat.of (𝓞 K))))]
  infer_instance

include hi Q in
/-- Arithmetic presentation interface for `RelativeDiagonal.fiber_sft`. -/
theorem absolute_of_presentation : IsAffine D.U ∧ LocallyOfFiniteType (terminal.from D.U) := by
  have := absolute_lfp T hi Q
  exact ⟨obj_affine T, inferInstance⟩

include hi Q in
/-- Specialize the relative diagonal construction at the prescribed complex point. -/
theorem fiber_sft (b : Sp ℂ ⟶ (placeOpen K s).toScheme) : IsSFT (pullback.fst b D.p) := by
  obtain ⟨ha, ht⟩ := absolute_of_presentation T hi Q
  exact RelativeDiagonal.fiber_sft D b

#print axioms obj_affine
#print axioms relative_inputs
#print axioms obj_sft
#print axioms projection_sft
#print axioms pullback_sft
#print axioms projection_affine
#print axioms fiber_affine
#print axioms chart_square
#print axioms fiber_square
#print axioms projection_lfp
#print axioms fiber_lfp
#print axioms of_presentation
#print axioms absolute_lfp
#print axioms absolute_of_presentation
#print axioms fiber_sft
end
end Positive.Active.ChartFiniteType
